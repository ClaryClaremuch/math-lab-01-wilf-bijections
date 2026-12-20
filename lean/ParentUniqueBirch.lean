import PermutationInsert

namespace WilfBirchDelete

open Wilf

theorem permutation_ext_values {n : Nat} {p q : Permutation n}
    (hvalues : p.values = q.values) : p = q := by
  cases p with
  | mk pv pi hpInv hpVal =>
    cases q with
    | mk qv qi hqInv hqVal =>
      change pv = qv at hvalues
      subst qv
      have hinj : Function.Injective pv := by
        intro x y h
        have h' := congrArg pi h
        simpa [hpInv] using h'
      have hInv : pi = qi := funext fun j => hinj (by
        calc
          pv (pi j) = j := hpVal j
          _ = pv (qi j) := (hqVal j).symm)
      subst qi
      rfl

def shiftOld (gap i : Nat) : Nat := if i < gap then i else i + 1

theorem insert_shiftOld_read {n gap i : Nat} (p : Permutation n) :
    insert p.read gap n (shiftOld gap i) = p.read i := by
  by_cases h : i < gap
  · simp [Wilf.insert, shiftOld, h]
  · have hnot : ¬ i + 1 < gap := by omega
    have hne : i + 1 ≠ gap := by omega
    simp [Wilf.insert, shiftOld, h, hnot, hne]

/-- With the gap fixed, equality of inserted children recovers the parent.
This proves the parent part of injectivity independently of the gap theorem. -/
theorem insertPermutation_parent_unique {n : Nat} {p q : Permutation n}
    {gap : Nat} (hg : gap ≤ n)
    (heq : insertPermutation p gap hg = insertPermutation q gap hg) : p = q := by
  have hread : ∀ i : Fin n, p.read i.val = q.read i.val := by
    intro i
    have h := congrArg (fun x : Permutation (n + 1) => x.read (shiftOld gap i.val)) heq
    change (insertPermutation p gap hg).read (shiftOld gap i.val) =
      (insertPermutation q gap hg).read (shiftOld gap i.val) at h
    rw [insertPermutation_read p gap hg, insertPermutation_read q gap hg,
      insert_shiftOld_read, insert_shiftOld_read] at h
    exact h
  have hvalues : p.values = q.values := by
    funext i
    apply Fin.ext
    have h := hread i
    simpa [Permutation.read] using h
  exact permutation_ext_values hvalues

/-- The full insertion input (parent together with a finite gap) is uniquely
recoverable from the typed child. -/
def insertInputMap {n : Nat} (x : Permutation n × Fin (n + 1)) : Permutation (n + 1) :=
  insertPermutation x.1 x.2.val (by omega)

theorem insertInputMap_injective {n : Nat} : Function.Injective (@insertInputMap n) := by
  intro x y heq
  rcases x with ⟨p, g⟩
  rcases y with ⟨q, h⟩
  have hgap : g.val = h.val := by
    have hi := congrArg (fun z : Permutation (n + 1) => (z.inverse ⟨n, by omega⟩).val) heq
    simpa [insertInputMap, insertPermutation, insertPermutationInverse] using hi
  have hFin : g = h := Fin.ext hgap
  subst h
  have hpq : p = q := by
    have hparent : insertPermutation p g.val (by omega) =
        insertPermutation q g.val (by omega) := by
      simpa [insertInputMap] using heq
    exact insertPermutation_parent_unique (gap := g.val) (by omega) hparent
  cases hpq
  rfl

#print axioms insert_shiftOld_read
#print axioms insertPermutation_parent_unique
#print axioms permutation_ext_values
#print axioms insertInputMap_injective

end WilfBirchDelete
