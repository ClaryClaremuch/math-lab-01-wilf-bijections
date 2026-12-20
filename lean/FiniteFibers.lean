import Std

/-!
Fiberwise transfer for a statistic-labelled correspondence. This uses only
the standard Lean environment, not Mathlib's Fintype/Finset layer.
-/

universe u v w

structure InversePair (α : Type u) (β : Type v) where
  forward : α → β
  backward : β → α
  left_inv : ∀ a, backward (forward a) = a
  right_inv : ∀ b, forward (backward b) = b

/-- A complete duplicate-free finite enumeration, represented by mutually
inverse rank and decode functions into a finite initial segment. -/
structure FiniteIndex (α : Type u) where
  size : Nat
  index : α → Fin size
  decode : Fin size → α
  decode_index : ∀ a, decode (index a) = a
  index_decode : ∀ i, index (decode i) = i

def FiniteIndex.asPair {α : Type u} (e : FiniteIndex α) :
    InversePair α (Fin e.size) where
  forward := e.index
  backward := e.decode
  left_inv := e.decode_index
  right_inv := e.index_decode

def finRankPair {n m : Nat} (h : n = m) : InversePair (Fin n) (Fin m) where
  forward := Fin.cast h
  backward := Fin.cast h.symm
  left_inv := by intro i; apply Fin.ext; rfl
  right_inv := by intro i; apply Fin.ext; rfl

def Fiber {α : Type u} {σ : Type w} (key : α → σ) (s : σ) :=
  {a : α // key a = s}

abbrev FiberCode {α : Type u} {σ : Type w} (key : α → σ) :=
  Sigma fun s : σ => Fiber key s

def packFiber {α : Type u} {σ : Type w} (key : α → σ) (a : α) : FiberCode key :=
  ⟨key a, ⟨a, rfl⟩⟩

def unpackFiber {α : Type u} {σ : Type w} (key : α → σ) (z : FiberCode key) : α :=
  z.2.1

def fiberPacking {α : Type u} {σ : Type w} (key : α → σ) :
    InversePair α (FiberCode key) where
  forward := packFiber key
  backward := unpackFiber key
  left_inv := by intro a; rfl
  right_inv := by
    intro z
    rcases z with ⟨s, a, h⟩
    cases h
    rfl

def InversePair.symm {α : Type u} {β : Type v} (e : InversePair α β) :
    InversePair β α where
  forward := e.backward
  backward := e.forward
  left_inv := e.right_inv
  right_inv := e.left_inv

def InversePair.comp {α : Type u} {β : Type v} {γ : Type w}
    (after : InversePair β γ) (before : InversePair α β) :
    InversePair α γ where
  forward := fun a => after.forward (before.forward a)
  backward := fun c => before.backward (after.backward c)
  left_inv := by intro a; rw [after.left_inv, before.left_inv]
  right_inv := by intro c; rw [before.right_inv, after.right_inv]

def matchFiberCodes {α : Type u} {β : Type v} {σ : Type w}
    (keyA : α → σ) (keyB : β → σ)
    (fiberMatch : ∀ s, InversePair (Fiber keyA s) (Fiber keyB s)) :
    InversePair (FiberCode keyA) (FiberCode keyB) where
  forward z := ⟨z.1, (fiberMatch z.1).forward z.2⟩
  backward z := ⟨z.1, (fiberMatch z.1).backward z.2⟩
  left_inv := by
    intro z
    rcases z with ⟨s, x⟩
    change Sigma.mk s ((fiberMatch s).backward ((fiberMatch s).forward x)) = Sigma.mk s x
    exact Sigma.ext rfl (by
      have h := (fiberMatch s).left_inv x
      simpa only [h] using (HEq.rfl : x ≍ x))
  right_inv := by
    intro z
    rcases z with ⟨s, y⟩
    change Sigma.mk s ((fiberMatch s).forward ((fiberMatch s).backward y)) = Sigma.mk s y
    exact Sigma.ext rfl (by
      have h := (fiberMatch s).right_inv y
      simpa only [h] using (HEq.rfl : y ≍ y))

/-- Fiberwise inverse pairs lift to an inverse pair of the complete objects. -/
def matchFibers {α : Type u} {β : Type v} {σ : Type w}
    (keyA : α → σ) (keyB : β → σ)
    (fiberMatch : ∀ s, InversePair (Fiber keyA s) (Fiber keyB s)) :
    InversePair α β :=
  InversePair.comp (fiberPacking keyB).symm
    (InversePair.comp (matchFiberCodes keyA keyB fiberMatch) (fiberPacking keyA))

def finiteIndexFiberPair {α : Type u} {β : Type v} {σ : Type w}
    (keyA : α → σ) (keyB : β → σ)
    (enumA : ∀ s, FiniteIndex (Fiber keyA s))
    (enumB : ∀ s, FiniteIndex (Fiber keyB s))
    (sameSize : ∀ s, (enumA s).size = (enumB s).size) :
    ∀ s, InversePair (Fiber keyA s) (Fiber keyB s) := by
  intro s
  exact InversePair.comp (enumB s).asPair.symm
    (InversePair.comp (finRankPair (sameSize s)) (enumA s).asPair)

/-- Equal finite cardinalities in every labelled fiber, witnessed by complete
finite indices, give a label-preserving global inverse pair. -/
def matchFibersOfFiniteIndices {α : Type u} {β : Type v} {σ : Type w}
    (keyA : α → σ) (keyB : β → σ)
    (enumA : ∀ s, FiniteIndex (Fiber keyA s))
    (enumB : ∀ s, FiniteIndex (Fiber keyB s))
    (sameSize : ∀ s, (enumA s).size = (enumB s).size) :
    InversePair α β :=
  matchFibers keyA keyB (finiteIndexFiberPair keyA keyB enumA enumB sameSize)

theorem matchFibers_preservesKey {α : Type u} {β : Type v} {σ : Type w}
    (keyA : α → σ) (keyB : β → σ)
    (fiberMatch : ∀ s, InversePair (Fiber keyA s) (Fiber keyB s))
    (a : α) : keyB ((matchFibers keyA keyB fiberMatch).forward a) = keyA a := by
  change keyB ((fiberMatch (keyA a)).forward ⟨a, rfl⟩).val = keyA a
  exact (fiberMatch (keyA a)).forward ⟨a, rfl⟩ |>.property

theorem matchFibers_preservesKey_backward {α : Type u} {β : Type v} {σ : Type w}
    (keyA : α → σ) (keyB : β → σ)
    (fiberMatch : ∀ s, InversePair (Fiber keyA s) (Fiber keyB s))
    (b : β) : keyA ((matchFibers keyA keyB fiberMatch).backward b) = keyB b := by
  change keyA ((fiberMatch (keyB b)).backward ⟨b, rfl⟩).val = keyB b
  exact (fiberMatch (keyB b)).backward ⟨b, rfl⟩ |>.property

theorem matchFibersOfFiniteIndices_preservesKey {α : Type u} {β : Type v} {σ : Type w}
    (keyA : α → σ) (keyB : β → σ)
    (enumA : ∀ s, FiniteIndex (Fiber keyA s))
    (enumB : ∀ s, FiniteIndex (Fiber keyB s))
    (sameSize : ∀ s, (enumA s).size = (enumB s).size)
    (a : α) :
    keyB ((matchFibersOfFiniteIndices keyA keyB enumA enumB sameSize).forward a) = keyA a :=
  matchFibers_preservesKey keyA keyB
    (finiteIndexFiberPair keyA keyB enumA enumB sameSize) a

#print axioms fiberPacking
#print axioms matchFiberCodes
#print axioms matchFibers
#print axioms matchFibers_preservesKey
#print axioms matchFibers_preservesKey_backward
#print axioms finiteIndexFiberPair
#print axioms matchFibersOfFiniteIndices
#print axioms matchFibersOfFiniteIndices_preservesKey
