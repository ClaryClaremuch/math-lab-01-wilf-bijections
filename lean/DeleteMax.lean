import PermutationInsert

namespace Wilf

def deletionShift (gap i : Nat) : Nat := if i < gap then i else i + 1
def deletionUnshift (gap i : Nat) : Nat := if i < gap then i else i - 1

def maxPosition {n : Nat} (q : Permutation (n + 1)) : Fin (n + 1) :=
  q.inverse ⟨n, by omega⟩

theorem values_injective {n : Nat} (q : Permutation n) {i j : Fin n}
    (h : q.values i = q.values j) : i = j := by
  have hinv := congrArg q.inverse h
  simpa only [q.inverse_values] using hinv

theorem deletion_unshift_shift (gap i : Nat) :
    deletionUnshift gap (deletionShift gap i) = i := by
  by_cases h : i < gap <;> simp [deletionUnshift, deletionShift, h] <;> omega

theorem deletion_shift_unshift (gap i : Nat) (h : i ≠ gap) :
    deletionShift gap (deletionUnshift gap i) = i := by
  by_cases hlt : i < gap
  · simp [deletionShift, deletionUnshift, hlt]
  · have hgt : gap < i := by omega
    have hnot : ¬ i - 1 < gap := by omega
    simp [deletionShift, deletionUnshift, hlt, hnot]
    omega

def deleteMaxIndex {n : Nat} (q : Permutation (n + 1)) (i : Fin n) : Fin (n + 1) :=
  ⟨deletionShift (maxPosition q).val i.val, by
    by_cases h : i.val < (maxPosition q).val
    · simp [deletionShift, h]
      omega
    · simp [deletionShift, h]⟩

theorem deleteMaxIndex_ne {n : Nat} (q : Permutation (n + 1)) (i : Fin n) :
    deleteMaxIndex q i ≠ maxPosition q := by
  apply Fin.ne_of_val_ne
  unfold deleteMaxIndex deletionShift
  by_cases h : i.val < (maxPosition q).val
  · simp [h]
    omega
  · simp [h]
    omega

def deleteMaxValues {n : Nat} (q : Permutation (n + 1)) : Fin n → Fin n := fun i =>
  let j := deleteMaxIndex q i
  let v := q.values j
  ⟨v.val, by
    have hne : j ≠ maxPosition q := deleteMaxIndex_ne q i
    have hvmax : q.values (maxPosition q) = ⟨n, by omega⟩ := q.values_inverse _
    have hval : v.val ≠ n := by
      intro h
      have heq : v = ⟨n, by omega⟩ := Fin.ext h
      have hji : q.values j = q.values (maxPosition q) := by
        calc
          q.values j = v := rfl
          _ = ⟨n, by omega⟩ := heq
          _ = q.values (maxPosition q) := hvmax.symm
      have hj := values_injective q hji
      exact hne (by simpa [j] using hj)
    have hv := v.isLt
    omega⟩

theorem deleteMaxInverseIndex_ne {n : Nat} (q : Permutation (n + 1)) (j : Fin n) :
    q.inverse (⟨j.val, by omega⟩ : Fin (n + 1)) ≠ maxPosition q := by
  intro h
  have hval := congrArg q.values h
  have hleft : q.values (q.inverse (⟨j.val, by omega⟩ : Fin (n + 1))) = ⟨j.val, by omega⟩ :=
    q.values_inverse _
  have hright : q.values (maxPosition q) = ⟨n, by omega⟩ := q.values_inverse _
  rw [h] at hleft
  rw [hright] at hleft
  have := congrArg Fin.val hleft
  change n = j.val at this
  omega

def deleteMaxInverse {n : Nat} (q : Permutation (n + 1)) : Fin n → Fin n := fun j =>
  let k := q.inverse (⟨j.val, by omega⟩ : Fin (n + 1))
  ⟨deletionUnshift (maxPosition q).val k.val, by
    have hk := k.isLt
    have hne : k ≠ maxPosition q := deleteMaxInverseIndex_ne q j
    unfold deletionUnshift
    split
    · omega
    · have hgt : (maxPosition q).val < k.val := by omega
      omega⟩

end Wilf

namespace Wilf

def deleteMaxPermutation {n : Nat} (q : Permutation (n + 1)) : Permutation n where
  values := deleteMaxValues q
  inverse := deleteMaxInverse q
  inverse_values := by
    intro i
    apply Fin.ext
    let k := deleteMaxIndex q i
    let v := q.values k
    have hvlt : v.val < n := by
      have hne := deleteMaxIndex_ne q i
      have hvmax : q.values (maxPosition q) = ⟨n, by omega⟩ := q.values_inverse _
      have hval' : v.val ≠ n := by
        intro h
        have heq : v = ⟨n, by omega⟩ := Fin.ext h
        have hji : q.values k = q.values (maxPosition q) := by
          calc
            q.values k = v := rfl
            _ = ⟨n, by omega⟩ := heq
            _ = q.values (maxPosition q) := hvmax.symm
        have hj := values_injective q hji
        exact hne (by simpa [k] using hj)
      omega
    have hval : (⟨v.val, by omega⟩ : Fin (n + 1)) = v := by
      apply Fin.ext
      rfl
    change deletionUnshift (maxPosition q).val
      (q.inverse (⟨v.val, by omega⟩ : Fin (n + 1))).val = i.val
    have hk := q.inverse_values k
    rw [hval, hk]
    exact deletion_unshift_shift (maxPosition q).val i.val
  values_inverse := by
    intro j
    apply Fin.ext
    let k := q.inverse (⟨j.val, by omega⟩ : Fin (n + 1))
    have hne : k ≠ maxPosition q := deleteMaxInverseIndex_ne q j
    have hneval : k.val ≠ (maxPosition q).val := by
      intro h
      exact hne (Fin.ext h)
    have hshift := deletion_shift_unshift (maxPosition q).val k.val hneval
    have hindex : deleteMaxIndex q (deleteMaxInverse q j) = k := by
      apply Fin.ext
      exact hshift
    change (q.values (deleteMaxIndex q (deleteMaxInverse q j))).val = j.val
    rw [hindex]
    have hq := q.values_inverse (⟨j.val, by omega⟩ : Fin (n + 1))
    exact congrArg Fin.val hq
#print axioms deleteMaxPermutation

end Wilf
