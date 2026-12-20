import PatternAvoidance

/-!
Existence statements for the two refinements. Some declaration names
come from an earlier approach. The propositions specify only inverse
and statistic laws. The witnesses in Bijections.lean use finite ranks.
-/

namespace Wilf

def insertRead {n : Nat} (p : Permutation n) (gap : Fin (n + 1)) (i : Nat) : Nat :=
  if i < gap.val then p.read i else if i = gap.val then n else p.read (i - 1)

noncomputable def ActiveA {n : Nat} (p : A n) : List (Fin (n + 1)) := by
  classical
  exact (List.ofFn (fun gap : Fin (n + 1) => gap)).filter fun gap => decide (
      ¬ Contains (n + 1) (insertRead p.1 gap) [2, 1, 4, 3] ∧
      ¬ Contains (n + 1) (insertRead p.1 gap) [2, 4, 6, 1, 3, 5])

noncomputable def ActiveB {n : Nat} (p : B n) : List (Fin (n + 1)) := by
  classical
  exact (List.ofFn (fun gap : Fin (n + 1) => gap)).filter fun gap =>
    decide (¬ Contains (n + 1) (insertRead p.1 gap) [2, 4, 1, 3])

def inverseDescents {n : Nat} (p : Permutation n) : List (Fin n) :=
  (List.ofFn (fun i : Fin n => i)).filter fun i => decide (
    if h : i.val + 1 < n then
      (p.inverse ⟨i.val + 1, h⟩).val < (p.inverse i).val
    else False)

def inverseLeftToRightMinima {n : Nat} (p : Permutation n) : List (Fin n) :=
  (List.ofFn (fun i : Fin n => i)).filter fun i => decide (
    ∀ j : Fin n, j.val < i.val → (p.inverse i).val < (p.inverse j).val)

def IsSkewCut {n : Nat} (p : Permutation n) (k : Nat) : Prop :=
  0 < k ∧ k < n ∧
    ∀ i j, i < k → k ≤ j → j < n → p.read j < p.read i

noncomputable def skewComponentCount {n : Nat} (p : Permutation n) : Nat := by
  classical
  exact if hn : n = 0 then 0 else
    1 + ((List.ofFn (fun k : Fin n => k)).filter fun k => decide (IsSkewCut p k.val)).length

abbrev A0 (n : Nat) := {p : A n // ¬ Contains n p.1.read [3, 1, 4, 2]}
abbrev B0 (n : Nat) := {p : B n // ¬ Contains n p.1.read [3, 1, 4, 2]}

/-- Joint preservation of the active count and both sets of inverse
positions. Active sites include the zero gap. -/
def TreeRefinement (n : Nat) : Prop :=
  ∃ (forward : A n → B n) (backward : B n → A n),
    (∀ p, backward (forward p) = p) ∧
    (∀ q, forward (backward q) = q) ∧
    (∀ p : A n,
      (ActiveA p).length = (ActiveB (forward p)).length ∧
      inverseDescents p.1 = inverseDescents (forward p).1 ∧
      inverseLeftToRightMinima p.1 = inverseLeftToRightMinima (forward p).1)

/-- A bijection of the restricted classes preserving component counts. -/
def RestrictedForestBijection (n : Nat) : Prop :=
  ∃ (forward : A0 n → B0 n) (backward : B0 n → A0 n),
    (∀ p, backward (forward p) = p) ∧
    (∀ q, forward (backward q) = q) ∧
    (∀ p : A0 n,
      skewComponentCount p.1.1 = skewComponentCount (forward p).1.1)

/-- A bijection of the full classes respecting the extra avoidance
condition and agreeing on the restricted subset with a component-preserving map. -/
def AvoidanceExtension (n : Nat) : Prop :=
  ∃ (g : A0 n → B0 n) (gInv : B0 n → A0 n)
    (F : A n → B n) (FInv : B n → A n),
    (∀ p, gInv (g p) = p) ∧ (∀ q, g (gInv q) = q) ∧
    (∀ p, FInv (F p) = p) ∧ (∀ q, F (FInv q) = q) ∧
    (∀ p : A0 n, (F p.1).1 = (g p).1.1) ∧
    (∀ p : A n,
      (¬ Contains n p.1.read [3, 1, 4, 2]) ↔
      (¬ Contains n (F p).1.read [3, 1, 4, 2])) ∧
    (∀ p : A0 n,
      skewComponentCount p.1.1 = skewComponentCount (g p).1.1)

/-- The active-site refinement and the separate avoidance extension,
including an explicit restriction to the smaller classes. -/
def BaselinePublicationTheorems (n : Nat) : Prop :=
  TreeRefinement n ∧ RestrictedForestBijection n ∧ AvoidanceExtension n

#print axioms ActiveA
#print axioms ActiveB
#print axioms inverseDescents
#print axioms inverseLeftToRightMinima
#print axioms skewComponentCount

end Wilf
