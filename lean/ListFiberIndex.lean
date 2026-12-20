import FiniteFibers

universe u v

namespace Wilf

private theorem get_idxOf_of_nodup {α : Type u} [BEq α] [LawfulBEq α]
    {xs : List α} (hn : xs.Nodup) {a : α} (ha : a ∈ xs) :
    xs.get ⟨xs.idxOf a, List.idxOf_lt_length_of_mem ha⟩ = a := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
      have hnd := List.nodup_cons.mp hn
      cases ha with
      | head =>
        simp
      | tail _ htail =>
        have hne : x ≠ a := by
          intro heq
          subst a
          exact hnd.1 htail
        have hbeq : (x == a) = false := beq_eq_false_iff_ne.mpr hne
        have ih' := ih hnd.2 htail
        simpa [List.idxOf_cons, hbeq] using ih'

private theorem idxOf_get_of_nodup {α : Type u} [BEq α] [LawfulBEq α]
    (xs : List α) (hn : xs.Nodup) (i : Fin xs.length) :
    xs.idxOf (xs.get i) = i.val := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
      have hnd := List.nodup_cons.mp hn
      cases i using Fin.cases with
      | zero => simp
      | succ i =>
          have hm : xs.get i ∈ xs := List.get_mem xs i
          have hne : x ≠ xs.get i := by
            intro heq
            apply hnd.1
            rw [heq]
            exact hm
          have hbeq : (x == xs.get i) = false := beq_eq_false_iff_ne.mpr hne
          have ih' := ih hnd.2 i
          have hget : (x :: xs).get i.succ = xs.get i := by simp
          rw [hget]
          rw [List.idxOf_cons, hbeq, ih']
          rfl

/-- A complete duplicate-free list enumerates the subtype of elements
satisfying its exact membership predicate. The index has the list's length. -/
noncomputable def finiteIndexOfList {α : Type u} [DecidableEq α]
    (xs : List α) (P : α → Prop) (nodup : xs.Nodup)
    (complete : ∀ x, x ∈ xs ↔ P x) : FiniteIndex {x : α // P x} := by
  classical
  letI : BEq α := inferInstance
  letI : LawfulBEq α := inferInstance
  exact {
    size := xs.length
    index x := ⟨xs.idxOf x.1, by
      apply List.idxOf_lt_length_of_mem
      exact complete x.1 |>.mpr x.2⟩
    decode i := ⟨xs.get i, (complete (xs.get i)).mp (List.get_mem xs i)⟩
    decode_index x := by
      apply Subtype.ext
      exact get_idxOf_of_nodup nodup ((complete x.1).mpr x.2)
    index_decode i := by
      apply Fin.ext
      exact idxOf_get_of_nodup xs nodup i }

/-- Specialization for a key-labeled finite class. Taking `α` to be `A n`,
`B n`, or a concrete history type gives the finite index of one exact
statistic fiber from its complete duplicate-free list. -/
noncomputable def finiteIndexOfFiberList {α : Type u} {σ : Type v}
    [DecidableEq α] (key : α → σ) (s : σ) (xs : List α)
    (nodup : xs.Nodup) (complete : ∀ x, x ∈ xs ↔ key x = s) :
    FiniteIndex (Fiber key s) :=
  finiteIndexOfList xs (fun x => key x = s) nodup complete

#print axioms get_idxOf_of_nodup
#print axioms idxOf_get_of_nodup
#print axioms finiteIndexOfList
#print axioms finiteIndexOfFiberList

end Wilf
