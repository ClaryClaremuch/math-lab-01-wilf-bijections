import PermutationInsert

namespace Wilf

/-- The position of a value in a permutation. -/
def position {n : Nat} (p : Permutation n) (v : Fin n) : Nat :=
  (p.inverse v).val

/-- The inverse-descent bit at adjacent values `i` and `i+1`. -/
def inverseDescentAt {n : Nat} (p : Permutation n) (i : Nat) (hi : i + 1 < n) : Bool :=
  decide (position p ⟨i + 1, hi⟩ < position p ⟨i, by omega⟩)

def inverseDescentBitBool {n : Nat} (p : Permutation n) (i : Nat) : Bool :=
  if h : i + 1 < n then inverseDescentAt p i h else false

def inverseDescentCount {n : Nat} (p : Permutation n) : Nat :=
  (List.range (n - 1)).countP (inverseDescentBitBool p)

def inverseLeftRecordAt {n : Nat} (p : Permutation n) (i : Nat) (hi : i < n) : Bool :=
  decide (∀ j : Fin i, position p ⟨i, hi⟩ <
    position p ⟨j.val, Nat.lt_trans j.isLt hi⟩)

def inverseLeftRecordBitBool {n : Nat} (p : Permutation n) (i : Nat) : Bool :=
  if h : i < n then inverseLeftRecordAt p i h else false

def inverseLeftRecordCount {n : Nat} (p : Permutation n) : Nat :=
  (List.range n).countP (inverseLeftRecordBitBool p)

inductive MainMoveLetter where
  | a | b
  deriving DecidableEq, BEq, Repr

structure MainMoveCode where
  letter : MainMoveLetter
  reset : Bool
  deriving DecidableEq, Repr

def mainMoveCode {n : Nat} (p : Permutation n) (gap : Nat) (hn : 0 < n) : MainMoveCode :=
  { letter := if gap ≤ position p ⟨n - 1, by omega⟩ then .b else .a
    reset := decide (gap = 0) }

/-- Existing adjacent-value inverse descents are preserved by inserting a new
maximum: both positions move through the same strictly increasing shift. -/
theorem insertPermutation_inverseDescentAt_old {n : Nat} (p : Permutation n)
    (gap : Nat) (hg : gap ≤ n) (i : Nat) (hi : i + 1 < n) :
    inverseDescentAt (insertPermutation p gap hg) i (by omega) =
      inverseDescentAt p i hi := by
  unfold inverseDescentAt position
  simp only [insertPermutation, insertPermutationInverse,
    dif_neg (by omega : i ≠ n), dif_neg (by omega : i + 1 ≠ n)]
  apply decide_eq_decide.mpr
  exact shifted_lt_iff (gap := gap) (i := (p.inverse ⟨i + 1, hi⟩).val)
    (j := (p.inverse ⟨i, by omega⟩).val)

/-- The new top inverse-descent bit records whether the old maximum lies at or
to the right of the insertion gap. -/
theorem insertPermutation_inverseDescentAt_top {n : Nat} (p : Permutation n)
    (gap i : Nat) (hg : gap ≤ n) (hi : i + 1 = n) :
    inverseDescentAt (insertPermutation p gap hg) i (by omega) =
      decide (gap ≤ position p ⟨i, by omega⟩) := by
  unfold inverseDescentAt position
  change decide ((insertPermutationInverse p gap hg ⟨i + 1, by omega⟩).val <
      (insertPermutationInverse p gap hg ⟨i, by omega⟩).val) = _
  simp only [insertPermutationInverse, dif_pos hi, dif_neg (by omega : i ≠ n)]
  apply decide_eq_decide.mpr
  exact gap_lt_shifted_iff (gap := gap) (i := (p.inverse ⟨i, by omega⟩).val)

/-- The aggregate inverse-descent count gains exactly one when the old maximum
was at or to the right of the insertion gap. -/
theorem insertPermutation_inverseDescentCount {n : Nat} (p : Permutation n)
    (gap : Nat) (hg : gap ≤ n) (hn : 0 < n) :
    inverseDescentCount (insertPermutation p gap hg) =
      inverseDescentCount p +
        (if gap ≤ position p ⟨n - 1, by omega⟩ then 1 else 0) := by
  have hsub : n - 1 + 1 = n := by omega
  have hcongr : List.countP (inverseDescentBitBool (insertPermutation p gap hg))
      (List.range (n - 1)) = List.countP (inverseDescentBitBool p) (List.range (n - 1)) := by
    apply List.countP_congr
    intro i hi
    have hin : i < n - 1 := (List.mem_range.mp hi)
    have hv : i + 1 < n := by omega
    have hvnew : i + 1 < n + 1 := by omega
    have heq := insertPermutation_inverseDescentAt_old p gap hg i hv
    simpa [inverseDescentBitBool, hv, hvnew] using heq
  unfold inverseDescentCount
  have hnew : (n + 1) - 1 = n := by omega
  have hrange : List.range n = List.range (n - 1) ++ [n - 1] := by
    calc
      List.range n = List.range (n - 1 + 1) := congrArg List.range hsub.symm
      _ = List.range (n - 1) ++ [n - 1] := List.range_succ
  rw [hnew, hrange, List.countP_append, hcongr]
  simp only [List.countP_cons, List.countP_nil]
  have htop := insertPermutation_inverseDescentAt_top p gap (n - 1) hg (by omega)
  simp [inverseDescentBitBool, htop, show n - 1 < n by omega]

/-- The relative order of positions of two old values is unchanged. -/
theorem insertPermutation_oldPosition_lt_iff {n : Nat} (p : Permutation n)
    (gap : Nat) (hg : gap ≤ n) (i j : Nat) (hi : i < n) (hj : j < n) :
    position (insertPermutation p gap hg) ⟨i, by omega⟩ <
        position (insertPermutation p gap hg) ⟨j, by omega⟩ ↔
      position p ⟨i, hi⟩ < position p ⟨j, hj⟩ := by
  unfold position
  simp only [insertPermutation, insertPermutationInverse,
    dif_neg (by omega : i ≠ n), dif_neg (by omega : j ≠ n)]
  exact shifted_lt_iff

theorem insertPermutation_gap_lt_oldPosition_iff {n : Nat} (p : Permutation n)
    (gap : Nat) (hg : gap ≤ n) (j : Nat) (hj : j < n) :
    gap < position (insertPermutation p gap hg) ⟨j, by omega⟩ ↔
      gap ≤ position p ⟨j, hj⟩ := by
  unfold position
  simp only [insertPermutation, insertPermutationInverse, dif_neg (by omega : j ≠ n)]
  exact gap_lt_shifted_iff

theorem insertPermutation_position_newMax {n : Nat} (p : Permutation n)
    (gap : Nat) (hg : gap ≤ n) :
    position (insertPermutation p gap hg) ⟨n, by omega⟩ = gap := by
  simp [position, insertPermutation, insertPermutationInverse]

/-- Inserting a new maximum does not change whether any old value is a
left-to-right minimum in the inverse permutation. -/
theorem insertPermutation_inverseLeftRecordAt_old {n : Nat} (p : Permutation n)
    (gap i : Nat) (hg : gap ≤ n) (hi : i < n) :
    inverseLeftRecordAt (insertPermutation p gap hg) i (by omega) =
      inverseLeftRecordAt p i hi := by
  unfold inverseLeftRecordAt
  apply decide_eq_decide.mpr
  constructor
  · intro h j
    exact (insertPermutation_oldPosition_lt_iff p gap hg i j.val hi
      (Nat.lt_trans j.isLt hi)).mp (h j)
  · intro h j
    exact (insertPermutation_oldPosition_lt_iff p gap hg i j.val hi
      (Nat.lt_trans j.isLt hi)).mpr (h j)

/-- The new maximum is an inverse left-to-right minimum exactly when it is
inserted at the first gap. -/
theorem insertPermutation_inverseLeftRecordAt_top {n : Nat} (p : Permutation n)
    (gap : Nat) (hg : gap ≤ n) (hn : 0 < n) :
    inverseLeftRecordAt (insertPermutation p gap hg) n (by omega) = decide (gap = 0) := by
  unfold inverseLeftRecordAt
  apply decide_eq_decide.mpr
  constructor
  · intro h
    cases gap with
    | zero => rfl
    | succ k =>
      let v := p.values ⟨0, hn⟩
      have hv : v.val < n := v.isLt
      have hpos : position p v = 0 := congrArg Fin.val (p.inverse_values ⟨0, hn⟩)
      have hrec := h ⟨v.val, hv⟩
      rw [insertPermutation_position_newMax] at hrec
      have hle := (insertPermutation_gap_lt_oldPosition_iff p (k + 1) hg v.val hv).mp hrec
      simp [hpos] at hle
  · intro hgap
    subst gap
    intro j
    rw [insertPermutation_position_newMax]
    apply (insertPermutation_gap_lt_oldPosition_iff p 0 hg j.val j.isLt).mpr
    exact Nat.zero_le _

/-- The inverse left-record count increases exactly for insertion at gap zero. -/
theorem insertPermutation_inverseLeftRecordCount {n : Nat} (p : Permutation n)
    (gap : Nat) (hg : gap ≤ n) (hn : 0 < n) :
    inverseLeftRecordCount (insertPermutation p gap hg) =
      inverseLeftRecordCount p + (if gap = 0 then 1 else 0) := by
  have hcongr : List.countP (inverseLeftRecordBitBool (insertPermutation p gap hg))
      (List.range n) = List.countP (inverseLeftRecordBitBool p) (List.range n) := by
    apply List.countP_congr
    intro i hi
    have hin : i < n := List.mem_range.mp hi
    have hinNew : i < n + 1 := by omega
    have heq := insertPermutation_inverseLeftRecordAt_old p gap i hg hin
    simpa [inverseLeftRecordBitBool, hin, hinNew] using heq
  unfold inverseLeftRecordCount
  rw [List.range_succ, List.countP_append, hcongr]
  simp only [List.countP_cons, List.countP_nil]
  have htop := insertPermutation_inverseLeftRecordAt_top p gap hg hn
  simp [inverseLeftRecordBitBool, htop]

/-- The first insertion has no adjacent-value inverse descent and creates the
first inverse left-to-right record. -/
theorem insertPermutation_inverseStats_empty {p : Permutation 0} (gap : Nat)
    (hg : gap ≤ 0) :
    inverseDescentCount (insertPermutation p gap hg) = 0 ∧
      inverseLeftRecordCount (insertPermutation p gap hg) = 1 := by
  have hgap : gap = 0 := by omega
  subst gap
  constructor
  · simp [inverseDescentCount]
  · simp [inverseLeftRecordCount, inverseLeftRecordBitBool,
      inverseLeftRecordAt, position, insertPermutation, insertPermutationInverse]

/-- The paper's `b` and reset bits read off the two local inverse-statistic
increments for every move after the initial insertion. -/
theorem mainMoveCode_realizes_statistics {n : Nat} (p : Permutation n)
    (gap : Nat) (hg : gap ≤ n) (hn : 0 < n) :
    inverseDescentCount (insertPermutation p gap hg) = inverseDescentCount p +
        (if (mainMoveCode p gap hn).letter = .b then 1 else 0) ∧
      inverseLeftRecordCount (insertPermutation p gap hg) = inverseLeftRecordCount p +
        (if (mainMoveCode p gap hn).reset then 1 else 0) := by
  constructor
  · simpa [mainMoveCode, MainMoveLetter] using insertPermutation_inverseDescentCount p gap hg hn
  · simpa [mainMoveCode, MainMoveLetter] using insertPermutation_inverseLeftRecordCount p gap hg hn

#print axioms insertPermutation_inverseDescentAt_old
#print axioms insertPermutation_inverseDescentAt_top
#print axioms insertPermutation_inverseDescentCount
#print axioms insertPermutation_inverseLeftRecordAt_old
#print axioms insertPermutation_inverseLeftRecordAt_top
#print axioms insertPermutation_inverseLeftRecordCount
#print axioms insertPermutation_inverseStats_empty
#print axioms mainMoveCode_realizes_statistics

end Wilf
