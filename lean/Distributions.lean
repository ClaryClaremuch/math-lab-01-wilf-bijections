import Bijections

namespace Wilf
open History History.Geo WilfBirchTrace

variable {n : Nat}

private theorem filter_bit {f g : Fin n → Bool}
    (h : (indices n).filter f = (indices n).filter g) (i : Fin n) :
    f i = g i := by
  have hi : i ∈ indices n := List.mem_ofFn.mpr ⟨i,rfl⟩
  have e : i ∈ (indices n).filter f ↔ i ∈ (indices n).filter g := by rw [h]
  simpa [List.mem_filter,hi] using e

/-- The marked word and the two lists of positions define exactly the
same partition, including the first position and the empty case. -/
theorem trail_iff (p q : Permutation n) :
    trail p = trail q ↔
    inverseDescents p = inverseDescents q ∧
    inverseLeftToRightMinima p = inverseLeftToRightMinima q := by
  refine ⟨fun h => ⟨trail_descents h,trail_records h⟩,?_⟩
  rintro ⟨hd,hr⟩
  have d : ∀ i, DescentBit p i = DescentBit q i := filter_bit hd
  have r : ∀ i, RecordBit p i = RecordBit q i := filter_bit hr
  apply congrArg List.ofFn
  funext i
  have he : enters p i = enters q i := by
    by_cases hi : i.val = 0
    · simp [enters,hi]
    · have hb : i.val - 1 + 1 < n := by omega
      simpa [enters,hi,DescentBit,inverseDescentBitBool,inverseDescentAt,position,hb]
        using d ⟨i.val-1,by omega⟩
  rw [stamp,stamp,he,record_bit,record_bit,r]

/-- The ordered fibre for two prescribed lists of inverse positions. -/
noncomputable def slice (d l : List (Fin n)) (P : Permutation n → Prop) :=
  chooseList (perms n) (fun p =>
    inverseDescents p = d ∧ inverseLeftToRightMinima p = l ∧ P p)

private theorem compare_slice (d l : List (Fin n)) (r : Bool) (P : Nat → Prop)
    (f g : Permutation n → Prop)
    (ha : ∀ p, f p ↔ Good .A r p ∧ P (weight .A r 0 (word p)))
    (hb : ∀ p, g p ↔ Good .B r p ∧ P (weight .B r 0 (word p))) :
    (slice d l f).length = (slice d l g).length := by
  by_cases h : ∃ p : Permutation n, inverseDescents p = d ∧ inverseLeftToRightMinima p = l
  · obtain ⟨p,rfl,rfl⟩ := h
    refine Eq.trans ?_ ((level_equal n r (trail p) P).trans ?_)
    · apply congrArg List.length
      apply choose_congr
      intro q
      rw [ha,trail_iff]
      grind
    · apply congrArg List.length
      apply choose_congr
      intro q
      rw [hb,trail_iff]
      grind
  · apply congrArg List.length
    apply choose_congr
    intro p
    exact ⟨fun e => False.elim (h ⟨p,e.1,e.2.1⟩),
      fun e => False.elim (h ⟨p,e.1,e.2.1⟩)⟩

/-- Both rows of Theorem 1 as literal equalities of finite counts.
Here k includes the zero gap in the first row. -/
theorem distributions (n : Nat) (d l : List (Fin n)) (k : Nat) :
    (slice d l (fun p => ∃ h : Main .A p, (ActiveA ⟨p,h⟩).length = k)).length =
    (slice d l (fun p => ∃ h : Main .B p, (ActiveB ⟨p,h⟩).length = k)).length ∧
    (slice d l (fun p => Main .A p ∧ Avoids p [3,1,4,2] ∧ skewComponentCount p = k)).length =
    (slice d l (fun p => Main .B p ∧ Avoids p [3,1,4,2] ∧ skewComponentCount p = k)).length := by
  constructor
  · apply compare_slice d l false (fun j => j + 1 = k)
    · intro p
      simp [Good,activeA_label]
    · intro p
      simp [Good,activeB_label]
  · apply compare_slice d l true (fun j => j = k)
    · intro p
      simp [Good,Clean,skew_label,and_assoc]
    · intro p
      have e : skewComponentCount p = weight .B true 0 (word p) := skew_label p
      simp [Good,Clean,e,and_assoc]

end Wilf

#check Wilf.distributions
#print axioms Wilf.trail_iff
#print axioms Wilf.distributions
