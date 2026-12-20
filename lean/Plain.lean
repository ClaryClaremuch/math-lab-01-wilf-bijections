import Interior

namespace History.Geo

/-- The current plain block lies above a formerly eligible gap.
If that gap was past the first entry, the old prefix ends below x. -/
structure Block (r : Bool) (x : Nat) (p u v : Seq) : Prop where
  above : Lower (x::p) u
  below : Below x v
  legal : Ok2413 (x::p) v
  strong : r = true → Lower v (x::p)
  kills : ∀ c d, p = c ++ d → d ≠ [] → (∃ a ∈ d, a < x) ∧ u ≠ []

variable {r : Bool} {x a b c N : Nat} {l s t u v w p : Seq}

theorem Block.hi (h : Block r x p u v) : Above x u := h.above _ (by simp)
theorem Block.lo (h : Block r x p u v) (ha : a ∈ u) : Below a (x::p) :=
  fun _ hb => h.above _ hb _ ha

theorem Block.ins (h : Block r x p (l ++ s) v) (hn : Below N (x::p)) :
    Block r x p (l ++ N::s) v := by
  refine ⟨?_,h.below,h.legal,h.strong,?_⟩
  · intro a ha
    exact (show Above a (l ++ s) from h.above _ ha).ins (hn _ ha)
  · intro c d e ne
    exact ⟨(h.kills c d e ne).1,by simp⟩

theorem Block.dead (h : Block r x (l ++ s) u v) (hne : s ≠ []) :
    ¬ Eligible .B r 0 (x::l) (s ++ (u ++ v)) := by
  intro he
  obtain ⟨⟨b,hb,hbx⟩,hu⟩ := h.kills l s rfl hne
  obtain ⟨c,u,rfl⟩ := List.exists_cons_of_ne_nil hu
  exact he.1 (show x ∈ x::l by simp) (Pair.cross hb (show c ∈ c::u ++ v by simp))
    hbx (h.hi _ (by simp))

theorem Block.ok (h : Block r x p (l ++ s) v) :
    Eligible .B r 0 ((x::p) ++ l) (s ++ v) ↔ Eligible .B r 0 l s := by
  constructor
  · intro he
    refine ⟨?_,?_⟩
    · exact fun _ _ _ ha q => he.1 (List.mem_append.mpr (.inr ha)) (q.post _)
    · exact fun hr => ⟨fun _ _ _ p hc => (he.2 hr).1 (p.pre _)
        (List.mem_append.mpr (.inl hc)),guard_zero⟩
  · intro he
    refine ⟨?_,?_⟩
    · intro a b c ha q hba hac
      rcases List.mem_append.mp ha with ha|ha
      · have nb : b ∉ s := fun hb => Nat.lt_asymm hba
          (h.above _ ha _ (List.mem_append.mpr (.inr hb)))
        exact h.legal ha (q.of_left nb) hba hac
      · have := h.hi.left _ ha
        exact he.1 ha (q.of_right (h.below.not_mem (by omega))) hba hac
    · intro hr
      refine ⟨?_,guard_zero⟩
      intro a b c q hc hbc hca
      rcases pair_append.mp q with hp|hp|hp
      · rcases List.mem_append.mp hc with hc|hc
        · have := h.above _ hp.left _ (List.mem_append.mpr (.inr hc))
          omega
        · have := h.strong hr _ hc _ hp.right
          omega
      · have := h.above _ hp.1 _ (List.mem_append.mpr (.inl hp.2))
        omega
      · have := h.hi.left _ hp.right
        exact (he.2 hr).1 hp ((List.mem_append.mp hc).resolve_right
          (h.below.not_mem (by omega))) hbc hca

theorem Block.interior (h : Block r x p u v) : Interior .B r 0 0 (x::p) u v where
  ok l s eq := by subst u; exact h.ok
  dir l s eq := by subst u; exact plain_dir (Nat.zero_le _) h.above h.below

theorem low_end (hs : Below x s) (hne : s ≠ []) (eq : l ++ s = t ++ u)
    (nu : u ≠ []) : ∃ a ∈ u, a < x := by
  rcases List.append_eq_append_iff.mp eq with ⟨v,_,rfl⟩|⟨v,_,rfl⟩
  · obtain ⟨a,w,rfl⟩ := List.exists_cons_of_ne_nil nu
    exact ⟨a,by simp,hs.right.hd⟩
  · obtain ⟨a,w,rfl⟩ := List.exists_cons_of_ne_nil hne
    exact ⟨a,by simp,hs.hd⟩

theorem Block.next (hne : s ≠ []) (hl : Below x s) (hv : Below x v)
    (hN : Below N (x::l++s)) (he : Terminal .B r 0 (x::l++s) v) :
    Block r x (l++s) [N] v := by
  refine ⟨?_,hv,?_,?_,?_⟩
  · intro a ha b hb
    have e := List.mem_singleton.mp hb
    subst b
    exact hN _ ha
  · cases r with
    | false => exact he
    | true => exact Strong.basic (m := .B) he
  · intro hr
    subst r
    exact (show Strong 0 (x::l++s) v from he).2
  · intro c d e ne
    exact ⟨low_end hl hne e ne,by simp⟩

theorem block_reset (r : Bool) (hv : Below x v) : Block r x [] [] v := by
  refine ⟨by simp [Lower],hv,?_,?_,?_⟩
  · intro a b c ha p _ hac
    have := List.mem_singleton.mp ha
    have := hv _ p.right
    omega
  · intro _ a ha b hb
    have := List.mem_singleton.mp hb
    subst b
    exact hv _ ha
  · intro c d e ne
    simp at e
    exact False.elim (ne e.2)

/-- In a plain or initial frame precisely the end gap of the inner
interval gives a component boundary. -/
theorem plain_strong {z : Nat} (hp : High z (x::p)) (hu : Lower (x::p) (l ++ s))
    (hv : Lower v (x::p)) :
    Strong z ((x::p) ++ l) (s ++ v) ↔ s = [] := by
  constructor
  · intro h
    cases s with
    | nil => rfl
    | cons a s =>
      have := h.2 a (by simp) x (by simp)
      have := hu x (by simp) a (by simp)
      omega
  · rintro rfl
    simp only [List.nil_append, List.append_nil] at *
    constructor
    · intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact hp _ ha
      · exact Nat.le_trans (hp x (by simp)) (Nat.le_of_lt (hu x (by simp) _ ha))
    · intro a ha b hb
      rcases List.mem_append.mp hb with hb|hb
      · exact hv _ ha _ hb
      · exact Nat.lt_trans (hv _ ha x (by simp)) (hu x (by simp) _ hb)

end History.Geo
