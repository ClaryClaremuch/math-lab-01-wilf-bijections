import Bijections

namespace Wilf

/-- The two maps used in this report, specified without intermediate
state, formal-series, trace or fibre definitions in the conclusion. -/
theorem result (n : Nat) :
    (∀ p : A n, (full n).backward ((full n).forward p) = p) ∧
    (∀ q : B n, (full n).forward ((full n).backward q) = q) ∧
    (∀ p : A n, let q := (full n).forward p
      (ActiveA p).length = (ActiveB q).length ∧
      inverseDescents p.val = inverseDescents q.val ∧
      inverseLeftToRightMinima p.val = inverseLeftToRightMinima q.val) ∧
    (∀ p : A n, (extension n).backward ((extension n).forward p) = p) ∧
    (∀ q : B n, (extension n).forward ((extension n).backward q) = q) ∧
    (∀ p : A n, let q := (extension n).forward p
      inverseDescents p.val = inverseDescents q.val ∧
      inverseLeftToRightMinima p.val = inverseLeftToRightMinima q.val ∧
      (Avoids p.val [3,1,4,2] ↔ Avoids q.val [3,1,4,2]) ∧
      (Avoids p.val [3,1,4,2] → skewComponentCount p.val = skewComponentCount q.val)) := by
  refine ⟨(full n).left_inv,(full n).right_inv,?_,
    (extension n).left_inv,(extension n).right_inv,?_⟩
  · intro p
    obtain ⟨ht,ha⟩ := full_trace p
    exact ⟨ha,trail_descents ht,trail_records ht⟩
  · intro p
    have ht := extension_trace p
    exact ⟨trail_descents ht,trail_records ht,extension_clean p,extension_skew p⟩

end Wilf

#check Wilf.result
#print axioms Wilf.result
