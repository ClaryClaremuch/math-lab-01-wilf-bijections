import PermutationInsert
import DeleteMax

namespace Wilf

theorem deleteMax_read {n : Nat} (q : Permutation (n + 1)) (i : Nat) (hi : i < n) :
    (deleteMaxPermutation q).read i = q.read (deletionShift (maxPosition q).val i) := by
  have hshift : deletionShift (maxPosition q).val i < n + 1 := by
    by_cases h : i < (maxPosition q).val
    · simp [deletionShift, h]
      omega
    · simp [deletionShift, h]
      omega
  unfold Permutation.read
  rw [dif_pos hi, dif_pos hshift]
  simp [deleteMaxPermutation, deleteMaxValues, deleteMaxIndex, deletionShift]

theorem permutation_eq_of_read_eq {n : Nat} {p q : Permutation n}
    (h : ∀ i, p.read i = q.read i) : p = q := by
  have hv : p.values = q.values := by
    funext i
    apply Fin.ext
    simpa [Permutation.read] using h i.val
  have hi : p.inverse = q.inverse := by
    funext j
    have hvj : p.values (q.inverse j) = j := by rw [hv]; exact q.values_inverse j
    calc
      p.inverse j = p.inverse (p.values (q.inverse j)) := by rw [hvj]
      _ = q.inverse j := p.inverse_values _
  cases p
  cases q
  simp_all

theorem insert_deleteMax_reconstruct {n : Nat} (q : Permutation (n + 1)) :
    insertPermutation (deleteMaxPermutation q) (maxPosition q).val
      (by have h := (maxPosition q).isLt; omega) = q := by
  apply permutation_eq_of_read_eq
  intro i
  by_cases hi : i < n + 1
  · let gap := (maxPosition q).val
    have hg : gap ≤ n := by have h := (maxPosition q).isLt; omega
    have hglt : gap < n + 1 := (maxPosition q).isLt
    have hmax : q.read gap = n := by
      have hidx : (⟨gap, hglt⟩ : Fin (n + 1)) = maxPosition q := Fin.ext rfl
      have hval : q.values (maxPosition q) = ⟨n, by omega⟩ := q.values_inverse _
      simp [Permutation.read, hglt, hidx, hval]
    have hins := insertPermutation_read (deleteMaxPermutation q) gap hg i
    change (insertPermutation (deleteMaxPermutation q) gap hg).read i = q.read i
    rw [hins]
    by_cases hgap : i = gap
    · simp [insert, hgap, hmax]
    · by_cases hleft : i < gap
      · have hold : i < n := by omega
        unfold insert
        simp only [if_pos hleft]
        rw [deleteMax_read q i hold]
        have hleft' : i < (maxPosition q).val := by simpa [gap] using hleft
        simp [deletionShift, hleft']
      · have hright : gap < i := by omega
        have hold : i - 1 < n := by omega
        unfold insert
        rw [if_neg hleft, if_neg hgap]
        rw [deleteMax_read q (i - 1) hold]
        have hs : deletionShift gap (i - 1) = i := by
          unfold deletionShift
          have hnot : ¬ i - 1 < gap := by omega
          simp [hnot]
          omega
        rw [hs]
  · rw [insertPermutation_read]
    have hleft : ¬ i < (maxPosition q).val := by have := (maxPosition q).isLt; omega
    have hgap : i ≠ (maxPosition q).val := by have := (maxPosition q).isLt; omega
    have htail : ¬ i - 1 < n := by omega
    simp [Permutation.read, hi, insert, hleft, hgap, htail]

#print axioms insert_deleteMax_reconstruct

end Wilf
