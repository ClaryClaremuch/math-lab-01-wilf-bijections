import Gaps

namespace History.Geo

def Pure (l r : Seq) : Prop :=
  Inc l ∧ ∀ ⦃a b c d⦄, Pair a b l → Pair c d r → c < a → a < d → d < b → False

def Maximal (l r : Seq) : Prop :=
  Pure l r ∧ ∀ u v, r = u ++ v → u ≠ [] → ¬ Pure (l ++ u) v

def Run (w : Seq) (k : Nat) : Prop :=
  ∃ l r, w = l ++ r ∧ l.length = k ∧ Maximal l r

/-- The low prefix ends just before the first entry at least z. -/
def Lead (z : Nat) (w : Seq) (k : Nat) : Prop :=
  ∃ l r, w = l ++ r ∧ l.length = k ∧ Below z l ∧
    (r = [] ∨ ∃ b s, r = b :: s ∧ z ≤ b)

/-- In a marked frame the anchors seen below M remember a maximal
prefix of the word just before the latest lower insertion. -/
structure Fence (x M : Nat) (u w : Seq) : Prop where
  xm : x < M
  upper : Above x u
  distinct : M ∉ u
  lower : Below M w
  witness : ∃ c ∈ w, c < x
  stop : Maximal (x :: low M u) w
  unique : ((x :: low M u) ++ w).Nodup

variable {a b c d x M z k : Nat} {l r s t u v w p : Seq}

theorem Pure.shrink (h : Pure (l ++ s) r) : Pure l (s ++ r) := by
  refine ⟨h.1.sub, ?_⟩
  intro a b c d pab pcd hca had hdb
  have nc : c ∉ s := fun hc =>
    Nat.lt_asymm hca (h.1 (Pair.cross pab.left hc))
  exact h.2 (pab.post _) (pcd.of_left nc) hca had hdb

theorem Pure.fewer_right (h : Pure l (r ++ s)) : Pure l r :=
  ⟨h.1, fun _ _ _ _ pab pcd => h.2 pab (pcd.post _)⟩

theorem Maximal.ext (h : Maximal l r) (eq : r = a :: t) : ¬ Pure (l ++ [a]) t :=
  h.2 [a] t eq (by simp)

theorem maximal_cons (h : Pure l (a :: t)) (hn : ¬ Pure (l ++ [a]) t) :
    Maximal l (a :: t) := by
  refine ⟨h, ?_⟩
  intro u v eq ne hu
  obtain ⟨b,w,rfl⟩ := List.exists_cons_of_ne_nil ne
  simp only [List.cons_append, List.cons.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  apply hn
  apply Pure.shrink
  simpa using hu

theorem maximal_nil (h : Pure l []) : Maximal l [] := by
  refine ⟨h, ?_⟩
  intro u v eq ne
  simp at eq
  exact False.elim (ne eq.1)

theorem run_empty : Run [] 0 := by
  exact ⟨[],[],rfl,rfl,maximal_nil (by simp [Pure, Inc])⟩

theorem lead_empty (z) : Lead z [] 0 :=
  ⟨[],[],rfl,rfl,by simp [Below],.inl rfl⟩

theorem lead_head (hx : z ≤ x) : Lead z (x::w) 0 :=
  ⟨[],x::w,rfl,rfl,by simp [Below],.inr ⟨x,w,rfl,hx⟩⟩

theorem Lead.pad (h : Lead z w k) (hx : x < z) : Lead z (x::w) (k+1) := by
  obtain ⟨l,r,rfl,hl,hb,ht⟩ := h
  exact ⟨x::l,r,rfl,by simp [hl],hb.cons hx,ht⟩

theorem Pure.cons (h : Pure l r) (hl : Above x l) (hr : Above x r) : Pure (x::l) r := by
  refine ⟨h.1.cons hl, ?_⟩
  intro a b c d pab pcd hca had hdb
  rcases pair_cons.mp pab with ⟨rfl,_⟩|p
  · have := hr _ pcd.left
    omega
  · exact h.2 p pcd hca had hdb

theorem Pure.tail (h : Pure (x::l) r) : Pure l r :=
  ⟨h.1.tail, fun _ _ _ _ pab => h.2 (pab.head x)⟩

theorem Run.pad (h : Run w k) (hx : Above x w) : Run (x::w) (k+1) := by
  obtain ⟨l,r,rfl,hl,hm⟩ := h
  refine ⟨x::l,r,rfl,by simp [hl],hm.1.cons hx.left hx.right,?_⟩
  intro u v e ne hu
  exact hm.2 u v e ne hu.tail

theorem Run.init (h : Run u k) (hu : Above x u) (hp : Below x p) :
    Run (x :: u ++ p) (k+1) := by
  obtain ⟨l,r,rfl,hl,hm⟩ := h
  have htop := hm.1.cons hu.left hu.right
  have pure : Pure (x::l) (r ++ p) := by
    refine ⟨htop.1, ?_⟩
    intro a b c d pab pcd hca had hdb
    have hax : x ≤ a := by
      rcases List.mem_cons.mp pab.left with rfl|ha
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (hu.left _ ha)
    exact htop.2 pab (pcd.of_right (hp.not_mem (by omega))) hca had hdb
  refine ⟨x::l,r++p,by simp,by simp [hl],pure,?_⟩
  intro s t eq ne hs
  rcases List.append_eq_append_iff.mp eq with ⟨w,rfl,_⟩|⟨w,_,rfl⟩
  · cases w with
    | nil =>
      simp only [List.append_nil] at ne hs
      have et : t = p := by simpa using eq.symm
      subst t
      exact hm.2 r [] (by simp) ne (by
        have h' : Pure (l ++ r) ([] ++ p) := hs.tail
        exact h'.fewer_right)
    | cons y ys =>
      have ty : y ∈ p := by
        have ep := List.append_cancel_left (show r ++ p = r ++ (y::ys ++ t) by simpa using eq)
        simp [ep]
      have := hp y ty
      have := hs.1.fst y (by simp)
      omega
  · exact hm.2 s w (by
      have er := List.append_cancel_right (show r ++ p = (s++w) ++ p by simpa using eq)
      exact er) ne hs.tail.fewer_right

theorem Fence.ins (f : Fence x M (l ++ r) w) (hn : M < a) :
    Fence x M (l ++ a::r) w := by
  refine ⟨f.xm, f.upper.ins (Nat.lt_trans f.xm hn), ?_, f.lower, f.witness, ?_, ?_⟩
  · have := f.distinct
    simp only [List.mem_append, List.mem_cons] at *
    grind
  · rw [low_insert _ _ (Nat.le_of_lt hn)]
    exact f.stop
  · rw [low_insert _ _ (Nat.le_of_lt hn)]
    exact f.unique

theorem Fence.anchors (f : Fence x M u w) : Inc (x :: low M u) := f.stop.1.1

theorem Fence.back (f : Fence x M u w) (hv : Below x v) :
    ∀ a ∈ w ++ M::v, a ≤ M := by
  intro a ha
  simp only [List.mem_append, List.mem_cons] at ha
  rcases ha with ha|rfl|ha
  · exact Nat.le_of_lt (f.lower _ ha)
  · exact Nat.le_refl _
  · exact Nat.le_trans (Nat.le_of_lt (hv _ ha)) (Nat.le_of_lt f.xm)


theorem Fence.no_pair (f : Fence x M (l ++ r) w) (hv : Below x v)
    (pab : Pair a b (x::l)) (hb : b < M)
    (pcd : Pair c d (r ++ (w ++ M::v))) (hca : c < a) (had : a < d) (hdb : d < b) :
    False := by
  have hax : x ≤ a := by
    rcases List.mem_cons.mp pab.left with rfl|ha
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (f.upper.left _ ha)
  have hlow : Pair a b (x::low M l) := by
    rcases pair_cons.mp pab with ⟨rfl,hm⟩|h
    · exact pair_cons.mpr (.inl ⟨rfl,mem_low.mpr ⟨hm,hb⟩⟩)
    · exact (pair_low.mpr ⟨h,by omega,hb⟩).head _
  have hstop := f.stop.1
  rw [low_append, ← List.cons_append] at hstop
  have hc : c ∉ r := by
    intro h
    have := hstop.1 (Pair.cross hlow.left (mem_low.mpr ⟨h,by omega⟩))
    omega
  have hd : d ∉ M::v := by
    intro h
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := hv _ h
      omega
  exact hstop.2 (hlow.post _) ((pcd.of_left hc).of_right hd) hca had hdb

theorem Fence.run (f : Fence x M u w) (hv : Below x v) (lead : Lead M u k) :
    Run (x :: u ++ (w ++ M::v)) (k+1) := by
  obtain ⟨l,r,rfl,hl,hlo,hr⟩ := lead
  have pure : Pure (x::l) (r ++ (w ++ M::v)) := by
    have h := f.anchors
    rw [low_append, low_of_small hlo, ← List.cons_append] at h
    refine ⟨h.sub, ?_⟩
    intro a b c d pab pcd hca had hdb
    exact f.no_pair hv pab ((hlo.cons f.xm) b pab.right) pcd hca had hdb
  refine ⟨x::l,r ++ (w ++ M::v),by simp,by simp [hl],?_⟩
  rcases hr with rfl|⟨b,t,rfl,hb⟩
  · simp only [List.nil_append] at pure ⊢
    have hp := f.stop
    rw [List.append_nil, low_of_small hlo] at hp
    obtain ⟨c,hc,hcx⟩ := f.witness
    cases w with
    | nil => cases hc
    | cons a w =>
      apply maximal_cons pure
      intro h'
      exact hp.ext rfl h'.fewer_right
  · apply maximal_cons pure
    intro he
    have ne : M ≠ b := fun e => f.distinct (by simp [e])
    obtain ⟨c,hc,hcx⟩ := f.witness
    have ab : Pair x b ((x::l) ++ [b]) := Pair.cross (by simp) (by simp)
    have cd : Pair c M (t ++ (w ++ M::v)) := (Pair.cross hc (by simp)).pre _
    exact he.2 ab cd hcx f.xm (by omega)

theorem Pair.ne (p : Pair a b l) (hd : l.Nodup) : a ≠ b := by
  induction l with
  | nil => cases p
  | cons x l ih =>
    have h := List.nodup_cons.mp hd
    rcases pair_cons.mp p with ⟨rfl,hb⟩|h'
    · exact fun e => h.1 (e.symm ▸ hb)
    · exact ih h' h.2

/-- A violation of purity blocks every later insertion tested
against a larger entry on the right. -/
theorem impure_dead (hd : l.Nodup) (h : ¬ Pure l r) (hl : Below M l)
    (he : Basic .A l (r ++ M::v)) : False := by
  apply h
  constructor
  · intro a b p
    have e := he.1 p (show M ∈ r ++ M::v by simp) 
    have hn : ¬ b < a := fun hw => e hw (hl a p.left)
    exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt hn) (p.ne hd)
  · intro a b c d pab pcd hca had hdb
    exact he.2 pab (Triple.pair_mem pcd (by simp)) hca had hdb (hl _ pab.right)


theorem Fence.dead (f : Fence x M u (l ++ r)) (hne : l ≠ []) :
    ¬ Basic .A ((x::u) ++ l) (r ++ M::v) := by
  intro he
  have hd : (((x :: low M u) ++ l) ++ r).Nodup := by simpa using f.unique
  have high : Below M ((x::low M u) ++ l) :=
    ((show Below M (low M u) from fun _ h => (mem_low.mp h).2).cons f.xm).append f.lower.left
  have lift : ∀ ⦃a b⦄, Pair a b ((x :: low M u) ++ l) → Pair a b ((x::u) ++ l) := by
    intro a b p
    have eq : low M ((x::u) ++ l) = (x :: low M u) ++ l := by
      rw [low_append, low_of_small f.lower.left]
      simp [low, f.xm]
    rw [← eq] at p
    exact (pair_low.mp p).1
  exact impure_dead (v := v) (List.nodup_append.mp hd).1 (f.stop.2 _ _ rfl hne)
    high ⟨fun _ _ _ p => he.1 (lift p), fun _ _ _ _ _ p => he.2 (lift p)⟩

theorem Run.fence (hr : Run (x::s) (k+1)) (hlo : ∃ c ∈ s, c < x)
    (hm : Below M (x::s)) (hd : (x::s).Nodup) :
    ∃ l w, s = l ++ w ∧ l.length = k ∧ Inc l ∧ Below M l ∧ Fence x M l w := by
  obtain ⟨t,w,eq,ht,hmax⟩ := hr
  cases t with
  | nil => simp at ht
  | cons a l =>
    simp only [List.cons_append, List.cons.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    have h := hmax.1.1
    refine ⟨l,w,rfl,by simpa using ht,h.tail,hm.tail.left,
      hm.hd,h.fst,hm.tail.left.not_mem (Nat.le_refl _),hm.tail.right,?_,?_,?_⟩
    · obtain ⟨c,hc,hcx⟩ := hlo
      exact ⟨c,(List.mem_append.mp hc).resolve_left (h.fst.not_mem (by omega)),hcx⟩
    · rw [low_of_small hm.tail.left]
      exact hmax
    · rw [low_of_small hm.tail.left]
      exact hd

end History.Geo
