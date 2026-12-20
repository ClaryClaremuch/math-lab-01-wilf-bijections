import Order

namespace History.Geo

def Ok2143 (l r : Seq) : Prop :=
  ∀ ⦃a b c⦄, Pair a b l → c ∈ r → b < a → a < c → False
def Ok246135 (l r : Seq) : Prop :=
  ∀ ⦃a b c d e⦄, Pair a b l → Triple c d e r → c < a → a < d → d < b → b < e → False
def Ok2413 (l r : Seq) : Prop :=
  ∀ ⦃a b c⦄, a ∈ l → Pair b c r → b < a → a < c → False
def Ok3142 (l r : Seq) : Prop :=
  ∀ ⦃a b c⦄, Pair a b l → c ∈ r → b < c → c < a → False

def Guard (z : Nat) (l : Seq) : Prop :=
  ∀ ⦃a b⦄, Pair a b l → z ≤ a → b < z → False

def Basic : Side → Seq → Seq → Prop
  | .A, l, r => Ok2143 l r ∧ Ok246135 l r
  | .B, l, r => Ok2413 l r

def Eligible (m : Side) (r : Bool) (z : Nat) (l s : Seq) : Prop :=
  Basic m l s ∧ (r = true → Ok3142 l s ∧ Guard z l)

def Strong (z : Nat) (l s : Seq) : Prop := High z l ∧ Lower s l

def Terminal (m : Side) (r : Bool) (z : Nat) (l s : Seq) : Prop :=
  if r then Strong z l s else Basic m l s

def Wins (z : Nat) (l r : Seq) : Prop :=
  (0 < z ∧ Below z l) ∨ ∃ x ∈ r, Below x l

noncomputable def direction (z : Nat) (l r : Seq) : Letter := by
  classical
  exact if Wins z l r then .down else .up

variable {m : Side} {r : Bool} {z x a b c y N : Nat} {l s t u v w : Seq}

theorem guard_zero : Guard 0 l := by
  intro a b _ _ hb
  omega

theorem High.guard (h : High z l) : Guard z l :=
  fun _ _ p _ hb => (Nat.not_lt.mpr (h _ p.right)) hb

theorem Strong.basic (h : Strong z l s) : Basic m l s := by
  cases m with
  | A =>
    constructor
    · intro a b c p hc _ hac
      have := h.2 _ hc _ p.left
      omega
    · intro a b c d e p q _ had _ _
      have := h.2 _ q.snd.left _ p.left
      omega
  | B =>
    intro a b c ha q _ hac
    have := h.2 _ q.right _ ha
    omega

theorem Strong.eligible (h : Strong z l s) : Eligible m r z l s := by
  refine ⟨h.basic, fun _ => ⟨?_, h.1.guard⟩⟩
  intro a b c p hc hbc _
  have := h.2 _ hc _ p.right
  omega

theorem front_ok (m r z s) : Eligible m r z [] s := by
  cases m <;> simp [Eligible, Basic, Ok2143, Ok246135, Ok2413, Ok3142, Guard]

theorem active_false : Eligible m false z l s ↔ Basic m l s := by
  simp [Eligible]

theorem lower_strong (hz : z ≤ x) (hs : Below x s)
    (h : Eligible m true z (x::l) s) (hd : ∀ a ∈ l, a ∉ s) :
    Strong z (x::l) s := by
  obtain ⟨ha,hg⟩ := h.2 rfl
  constructor
  · intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact hz
    · exact Nat.le_of_not_lt (hg (pair_cons.mpr (.inl ⟨rfl,hb⟩)) hz)
  · intro c hc b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact hs _ hc
    · have ne : b ≠ c := by intro e; subst c; exact hd b hb hc
      have e : ¬ b < c := fun hbc => ha (pair_cons.mpr (.inl ⟨rfl,hb⟩)) hc hbc (hs _ hc)
      omega

theorem lower_eligible (hz : z ≤ x) (hs : Below x s) (hd : ∀ a ∈ l, a ∉ s) :
    Eligible m r z (x::l) s ↔ Terminal m r z (x::l) s := by
  cases r with
  | false => exact active_false
  | true => exact ⟨fun h => lower_strong hz hs h hd, fun h => Strong.eligible h⟩

theorem front_added (hz : z ≤ x) (hl : Below x l) (hs : Below x s) :
    Terminal m r z (x::l) s ↔ Terminal m r z l s := by
  cases r with
  | true =>
    change Strong z (x::l) s ↔ Strong z l s
    simp [Strong, High, Lower, hz]
    intro _
    exact ⟨fun h a ha => (h a ha).2, fun h a ha => ⟨hs a ha, h a ha⟩⟩
  | false =>
    change Basic m (x::l) s ↔ Basic m l s
    cases m with
    | A =>
      constructor
      · exact fun h => ⟨fun _ _ _ p => h.1 (p.head x),
          fun _ _ _ _ _ p => h.2 (p.head x)⟩
      · intro h
        constructor
        · intro a b c p hc hba hac
          rcases pair_cons.mp p with ⟨rfl,_⟩|p
          · have := hs c hc; omega
          · exact h.1 p hc hba hac
        · intro a b c d e p q hca had hdb hbe
          rcases pair_cons.mp p with ⟨rfl,hb⟩|p
          · have := hl b hb; omega
          · exact h.2 p q hca had hdb hbe
    | B =>
      constructor
      · exact fun h _ _ _ ha => h (List.mem_cons.mpr (.inr ha))
      · intro h a b c ha q hba hac
        rcases List.mem_cons.mp ha with rfl|ha
        · have := hs c q.right; omega
        · exact h ha q hba hac

theorem Pair.insert (p : Pair a b (l ++ s)) (N : Nat) : Pair a b (l ++ N :: s) := by
  rcases pair_append.mp p with h|h|h
  · exact h.post _
  · exact Pair.cross h.1 (List.mem_cons.mpr (.inr h.2))
  · exact (h.head _).pre _

theorem Pair.erase (p : Pair a b (l ++ N :: s)) (ha : a ≠ N) (hb : b ≠ N) :
    Pair a b (l ++ s) := by
  rcases pair_append.mp p with h|h|h
  · exact h.post _
  · exact Pair.cross h.1 ((List.mem_cons.mp h.2).resolve_left hb)
  · exact ((pair_cons.mp h).resolve_left (fun e => ha e.1)).pre _

theorem terminal_ins (hz : z ≤ N) (hs : Below N s) :
    Terminal m r z (l ++ N :: t) s ↔ Terminal m r z (l ++ t) s := by
  cases r with
  | true =>
    change Strong z (l ++ N :: t) s ↔ Strong z (l ++ t) s
    simp only [Strong, High, Lower, List.mem_append, List.mem_cons]
    constructor
    · intro h
      exact ⟨fun _ ha => h.1 _ (ha.imp_right Or.inr), fun _ hc _ ha =>
        h.2 _ hc _ (ha.imp_right Or.inr)⟩
    · intro h
      constructor
      · intro b hb
        rcases hb with hb|rfl|hb
        · exact h.1 _ (.inl hb)
        · exact hz
        · exact h.1 _ (.inr hb)
      · intro c hc b hb
        rcases hb with hb|rfl|hb
        · exact h.2 _ hc _ (.inl hb)
        · exact hs _ hc
        · exact h.2 _ hc _ (.inr hb)
  | false =>
    change Basic m (l ++ N :: t) s ↔ Basic m (l ++ t) s
    cases m with
    | A =>
      constructor
      · exact fun h => ⟨fun _ _ _ p => h.1 (p.insert N),
          fun _ _ _ _ _ p => h.2 (p.insert N)⟩
      · intro h
        constructor
        · intro a b c p hc hba hac
          have := hs _ hc
          exact h.1 (p.erase (by omega) (by omega)) hc hba hac
        · intro a b c d e p q hca had hdb hbe
          have := hs _ q.snd.right
          exact h.2 (p.erase (by omega) (by omega)) q hca had hdb hbe
    | B =>
      constructor
      · intro h a b c ha
        apply h
        simp only [List.mem_append, List.mem_cons] at *
        exact ha.imp_right Or.inr
      · intro h a b c ha q hba hac
        have := hs _ q.right
        have ha' : a ∈ l ++ t := by
          simp only [List.mem_append, List.mem_cons] at ha ⊢
          exact ha.imp_right fun he => he.resolve_left (by omega)
        exact h ha' q hba hac

theorem dir_lower (hz : z ≤ x) (hs : Below x s) :
    direction z (x::l) s = .up := by
  have hn : ¬ Wins z (x::l) s := by
    rintro (⟨_,h⟩|⟨y,hy,h⟩)
    · have := h.hd; omega
    · have := h.hd; have := hs y hy; omega
  simp [direction, hn]

theorem dir_congr {Z : Nat} (h : Wins z l s ↔ Wins Z u v) :
    direction z l s = direction Z u v := by
  by_cases hw : Wins z l s
  · simp [direction, hw, h.mp hw]
  · simp [direction, hw, mt h.mpr hw]

end History.Geo
