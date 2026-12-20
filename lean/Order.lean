import State

namespace History.Geo

abbrev Seq := List Nat
abbrev Cut := Seq × Seq

def Pair (a b : Nat) : Seq → Prop
  | [] => False
  | x :: w => (a = x ∧ b ∈ w) ∨ Pair a b w

def Triple (a b c : Nat) : Seq → Prop
  | [] => False
  | x :: w => (a = x ∧ Pair b c w) ∨ Triple a b c w

variable {a b c d e x y z m : Nat} {l r s t u v : Seq}

@[simp] theorem pair_nil : ¬ Pair a b [] := id
@[simp] theorem triple_nil : ¬ Triple a b c [] := id
@[simp] theorem pair_cons : Pair a b (x :: l) ↔ a = x ∧ b ∈ l ∨ Pair a b l := Iff.rfl
@[simp] theorem triple_cons : Triple a b c (x :: l) ↔ a = x ∧ Pair b c l ∨ Triple a b c l := Iff.rfl

theorem pair_append : Pair a b (l ++ r) ↔
    Pair a b l ∨ a ∈ l ∧ b ∈ r ∨ Pair a b r := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.cons_append, pair_cons, List.mem_append, List.mem_cons, ih]
    grind

theorem triple_append : Triple a b c (l ++ r) ↔
    Triple a b c l ∨ Pair a b l ∧ c ∈ r ∨ a ∈ l ∧ Pair b c r ∨ Triple a b c r := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.cons_append, triple_cons, pair_append, List.mem_cons, pair_cons, ih]
    grind

theorem Pair.left (p : Pair a b l) : a ∈ l := by
  induction l with
  | nil => cases p
  | cons x l ih =>
    rcases pair_cons.mp p with h|h
    · exact List.mem_cons.mpr (.inl h.1)
    · exact List.mem_cons.mpr (.inr (ih h))

theorem Pair.right (p : Pair a b l) : b ∈ l := by
  induction l with
  | nil => cases p
  | cons x l ih =>
    rcases pair_cons.mp p with h|h
    · exact List.mem_cons.mpr (.inr h.2)
    · exact List.mem_cons.mpr (.inr (ih h))

theorem Pair.pre (p : Pair a b l) (s : Seq) : Pair a b (s ++ l) :=
  pair_append.mpr (.inr (.inr p))
theorem Pair.post (p : Pair a b l) (s : Seq) : Pair a b (l ++ s) :=
  pair_append.mpr (.inl p)
theorem Pair.head (p : Pair a b l) (x : Nat) : Pair a b (x :: l) :=
  pair_cons.mpr (.inr p)
theorem Pair.cross (ha : a ∈ l) (hb : b ∈ r) : Pair a b (l ++ r) :=
  pair_append.mpr (.inr (.inl ⟨ha,hb⟩))

theorem Triple.fst (p : Triple a b c l) : Pair a b l := by
  induction l with
  | nil => cases p
  | cons x l ih =>
    rcases triple_cons.mp p with h|h
    · exact pair_cons.mpr (.inl ⟨h.1, h.2.left⟩)
    · exact (ih h).head _

theorem Triple.snd (p : Triple a b c l) : Pair b c l := by
  induction l with
  | nil => cases p
  | cons x l ih =>
    rcases triple_cons.mp p with h|h
    · exact h.2.head _
    · exact (ih h).head _

theorem Triple.post (p : Triple a b c l) (s : Seq) : Triple a b c (l ++ s) :=
  triple_append.mpr (.inl p)
theorem Triple.pair_mem (p : Pair a b l) (hc : c ∈ r) : Triple a b c (l ++ r) :=
  triple_append.mpr (.inr (.inl ⟨p,hc⟩))

theorem Pair.of_left (p : Pair a b (l ++ r)) (ha : a ∉ l) : Pair a b r := by
  rcases pair_append.mp p with h|h|h
  · exact False.elim (ha h.left)
  · exact False.elim (ha h.1)
  · exact h

theorem Pair.of_right (p : Pair a b (l ++ r)) (hb : b ∉ r) : Pair a b l := by
  rcases pair_append.mp p with h|h|h
  · exact h
  · exact False.elim (hb h.2)
  · exact False.elim (hb h.right)

theorem Triple.of_left (p : Triple a b c (l ++ r)) (ha : a ∉ l) :
    Triple a b c r := by
  rcases triple_append.mp p with h|h|h|h
  · exact False.elim (ha h.fst.left)
  · exact False.elim (ha h.1.left)
  · exact False.elim (ha h.1)
  · exact h

theorem Triple.of_right (p : Triple a b c (l ++ r)) (hc : c ∉ r) :
    Triple a b c l := by
  rcases triple_append.mp p with h|h|h|h
  · exact h
  · exact False.elim (hc h.2)
  · exact False.elim (hc h.2.right)
  · exact False.elim (hc h.snd.right)

theorem pair_filter {f : Nat → Bool} : Pair a b (l.filter f) ↔
    Pair a b l ∧ f a = true ∧ f b = true := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases h : f x <;> simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte,
      pair_cons, List.mem_filter, ih] <;> grind

def low (m : Nat) (w : Seq) : Seq := w.filter fun a => decide (a < m)

theorem mem_low : a ∈ low m l ↔ a ∈ l ∧ a < m := by simp [low]
theorem pair_low : Pair a b (low m l) ↔ Pair a b l ∧ a < m ∧ b < m := by
  simp [low, pair_filter]
theorem low_append (m : Nat) (l r : Seq) : low m (l ++ r) = low m l ++ low m r :=
  List.filter_append _ _
theorem low_of_small (h : ∀ a ∈ l, a < m) : low m l = l := by
  exact List.filter_eq_self.mpr fun a ha => decide_eq_true (h a ha)
theorem low_insert (l r : Seq) (h : m ≤ x) :
    low m (l ++ x :: r) = low m (l ++ r) := by
  simp [low, Nat.not_lt.mpr h]

def Inc (l : Seq) : Prop := ∀ ⦃a b⦄, Pair a b l → a < b
def Above (x : Nat) (l : Seq) : Prop := ∀ a ∈ l, x < a
def Below (x : Nat) (l : Seq) : Prop := ∀ a ∈ l, a < x
def Lower (l r : Seq) : Prop := ∀ a ∈ l, ∀ b ∈ r, a < b
def High (z : Nat) (l : Seq) : Prop := ∀ a ∈ l, z ≤ a

theorem Inc.cons (h : Inc l) (hx : Above x l) : Inc (x::l) := by
  intro a b p
  rcases pair_cons.mp p with ⟨rfl,hb⟩|h'
  · exact hx _ hb
  · exact h h'

theorem Inc.tail (h : Inc (x::l)) : Inc l := fun _ _ p => h (p.head _)
theorem Inc.sub (h : Inc (l ++ r)) : Inc l := fun _ _ p => h (p.post _)
theorem Inc.right (h : Inc (l ++ r)) : Inc r := fun _ _ p => h (p.pre _)
theorem Inc.fst (h : Inc (x::l)) : Above x l :=
  fun _ ha => h (pair_cons.mpr (.inl ⟨rfl,ha⟩))

theorem Above.left (h : Above x (l ++ r)) : Above x l :=
  fun _ ha => h _ (List.mem_append.mpr (.inl ha))
theorem Above.right (h : Above x (l ++ r)) : Above x r :=
  fun _ ha => h _ (List.mem_append.mpr (.inr ha))
theorem Below.left (h : Below x (l ++ r)) : Below x l :=
  fun _ ha => h _ (List.mem_append.mpr (.inl ha))
theorem Below.right (h : Below x (l ++ r)) : Below x r :=
  fun _ ha => h _ (List.mem_append.mpr (.inr ha))

theorem Above.append (hl : Above x l) (hr : Above x r) : Above x (l ++ r) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hl a) (hr a)
theorem Below.append (hl : Below x l) (hr : Below x r) : Below x (l ++ r) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hl a) (hr a)

theorem Above.ins (h : Above x (l++r)) (hx : x < a) : Above x (l ++ a::r) := by
  intro b hb
  simp only [List.mem_append, List.mem_cons] at hb
  rcases hb with hb|rfl|hb
  · exact h.left _ hb
  · exact hx
  · exact h.right _ hb

theorem Below.not_mem (h : Below x l) (ha : x ≤ a) : a ∉ l :=
  fun hm => Nat.not_lt.mpr ha (h _ hm)
theorem Above.not_mem (h : Above x l) (ha : a ≤ x) : a ∉ l :=
  fun hm => Nat.not_lt.mpr ha (h _ hm)

theorem Below.cons (h : Below x l) (ha : a < x) : Below x (a::l) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hm
  · exact ha
  · exact h b hm

theorem Below.tail (h : Below x (a::l)) : Below x l := fun _ hb => h _ (List.mem_cons.mpr (.inr hb))
theorem Below.hd (h : Below x (a::l)) : a < x := h _ (by simp)
theorem Below.mono (h : Below x l) (he : x ≤ y) : Below y l :=
  fun _ hb => Nat.lt_of_lt_of_le (h _ hb) he

theorem Lower.left (h : Lower (l ++ r) s) : Lower l s :=
  fun _ ha => h _ (List.mem_append.mpr (.inl ha))
theorem Lower.right (h : Lower (l ++ r) s) : Lower r s :=
  fun _ ha => h _ (List.mem_append.mpr (.inr ha))

end History.Geo
