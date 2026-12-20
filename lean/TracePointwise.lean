import FormalTarget

namespace WilfBirchTrace

open Wilf

def DescentBit {n : Nat} (p : Permutation n) (i : Fin n) : Bool := decide (
  if h : i.val + 1 < n then
    (p.inverse ⟨i.val + 1, h⟩).val < (p.inverse i).val
  else False)

def RecordBit {n : Nat} (p : Permutation n) (i : Fin n) : Bool := decide (
  ∀ j : Fin n, j.val < i.val → (p.inverse i).val < (p.inverse j).val)

theorem filter_enum_eq_of_bits {α : Type} (xs : List α) (f g : α → Bool)
    (h : ∀ x, x ∈ xs → f x = g x) : xs.filter f = xs.filter g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx := h x (by simp)
      have ht : xs.filter f = xs.filter g := by
        apply ih
        intro y hy
        exact h y (by simp [hy])
      cases hfx : f x with
      | false =>
          have hgx : g x = false := by rw [← hx, hfx]
          simp [hfx, hgx, ht]
      | true =>
          have hgx : g x = true := by rw [← hx, hfx]
          simp [hfx, hgx, ht]

theorem inverseDescents_eq_of_pointwise {n : Nat} {p q : Permutation n}
    (h : ∀ i : Fin n, DescentBit p i ↔ DescentBit q i) :
    Wilf.inverseDescents p = Wilf.inverseDescents q := by
  unfold Wilf.inverseDescents
  apply filter_enum_eq_of_bits
  intro i hi
  simpa [DescentBit] using h i

theorem inverseRecords_eq_of_pointwise {n : Nat} {p q : Permutation n}
    (h : ∀ i : Fin n, RecordBit p i ↔ RecordBit q i) :
    Wilf.inverseLeftToRightMinima p = Wilf.inverseLeftToRightMinima q := by
  unfold Wilf.inverseLeftToRightMinima
  apply filter_enum_eq_of_bits
  intro i hi
  simpa [RecordBit] using h i

#print axioms inverseDescents_eq_of_pointwise
#print axioms inverseRecords_eq_of_pointwise

end WilfBirchTrace
