import Enumeration

namespace Wilf
open History History.Geo

variable {n : Nat}

noncomputable def fullKey (m : Side) (p : Permutation n) : Word × Nat :=
  (trail p, weight m false 0 (word p))

theorem full_part (m : Side) (u : Word) (j : Nat) :
    part m (@fullKey n m) (u,j) = level n m false u (fun i => i = j) := by
  apply choose_congr
  intro p
  simp [fullKey,Good]

theorem full_sizes (n) (s) :
    (part .A (@fullKey n .A) s).length = (part .B (@fullKey n .B) s).length := by
  obtain ⟨u,j⟩ := s
  rw [full_part,full_part,level_equal]

noncomputable def full (n : Nat) : InversePair (A n) (B n) :=
  byRank _ _ (full_sizes n)

theorem full_trace (p : A n) :
    trail p.val = trail ((full n).forward p).val ∧
      (ActiveA p).length = (ActiveB ((full n).forward p)).length := by
  have e : fullKey .B ((full n).forward p).val = fullKey .A p.val :=
    byRank_key _ _ (full_sizes n) p
  have hh := Prod.mk.inj e.symm
  rw [activeA_label,activeB_label]
  exact ⟨hh.1,congrArg Nat.succ hh.2⟩

theorem treeRefinement (n : Nat) : TreeRefinement n := by
  refine ⟨(full n).forward,(full n).backward,(full n).left_inv,(full n).right_inv,?_⟩
  intro p
  obtain ⟨ht,hs⟩ := full_trace p
  exact ⟨hs,trail_descents ht,trail_records ht⟩

/- The complementary classes are matched within each trace.
Inside the restricted classes a component count is also required. -/
open Classical in
noncomputable def splitKey (p : Permutation n) : Word × Option Nat :=
  (trail p, if Clean p then some (skewComponentCount p) else none)

theorem split_some (m : Side) (u : Word) (j : Nat) :
    part m (@splitKey n) (u,some j) = level n m true u (fun i => i = j) := by
  apply choose_congr
  intro p
  have eq : weight m true 0 (word p) = skewComponentCount p := by
    cases m <;> exact (skew_label p).symm
  by_cases hc : Clean p <;> simp [splitKey,Good,hc,eq] <;> grind

theorem split_sum (m : Side) (u : Word) :
    (part m (@splitKey n) (u,none)).length + (level n m true u (fun _ => True)).length =
      (level n m false u (fun _ => True)).length := by
  classical
  unfold part level
  rw [← sum_one,← sum_one,← sum_one,sumOn.add]
  apply sumOn.congr
  intro p
  by_cases hc : Clean p <;> simp [splitKey,Good,hc]

theorem split_sizes (n : Nat) (s) :
    (part .A (@splitKey n) s).length = (part .B (@splitKey n) s).length := by
  obtain ⟨u,j⟩ := s
  cases j with
  | some j => rw [split_some,split_some,level_equal]
  | none =>
    have ha := split_sum (n := n) .A u
    rw [level_equal,level_equal,← split_sum] at ha
    exact Nat.add_right_cancel ha

noncomputable def extension (n : Nat) : InversePair (A n) (B n) :=
  byRank _ _ (split_sizes n)

theorem extension_key (p : A n) :
    splitKey p.val = splitKey ((extension n).forward p).val :=
  (byRank_key _ _ (split_sizes n) p).symm

theorem extension_trace (p : A n) :
    trail p.val = trail ((extension n).forward p).val :=
  congrArg Prod.fst (extension_key p)

theorem extension_clean (p : A n) :
    Clean p.val ↔ Clean ((extension n).forward p).val := by
  have h := congrArg Prod.snd (extension_key p)
  by_cases hp : Clean p.val <;> by_cases hq : Clean ((extension n).forward p).val <;>
    simp [splitKey,hp,hq] at h ⊢

theorem extension_skew (p : A n) (h : Clean p.val) :
    skewComponentCount p.val = skewComponentCount ((extension n).forward p).val := by
  have e := congrArg Prod.snd (extension_key p)
  simpa [splitKey,h,(extension_clean p).mp h] using e

noncomputable def restricted (n : Nat) : InversePair (A0 n) (B0 n) where
  forward p := ⟨(extension n).forward p.val,(extension_clean p.val).mp p.property⟩
  backward q := ⟨(extension n).backward q.val,by
    apply (extension_clean _).mpr
    rw [(extension n).right_inv]
    exact q.property⟩
  left_inv p := Subtype.ext ((extension n).left_inv p.val)
  right_inv q := Subtype.ext ((extension n).right_inv q.val)

theorem restrictedForestBijection (n : Nat) : RestrictedForestBijection n :=
  ⟨(restricted n).forward,(restricted n).backward,
    (restricted n).left_inv,(restricted n).right_inv,fun p => extension_skew p.val p.property⟩

theorem avoidanceExtension (n : Nat) : AvoidanceExtension n :=
  ⟨(restricted n).forward,(restricted n).backward,
    (extension n).forward,(extension n).backward,
    (restricted n).left_inv,(restricted n).right_inv,
    (extension n).left_inv,(extension n).right_inv,
    fun _ => rfl,extension_clean,fun p => extension_skew p.val p.property⟩

theorem preservingBijection (n : Nat) : PreservingBijection n :=
  ⟨(extension n).forward,(extension n).backward,
    (extension n).left_inv,(extension n).right_inv,extension_clean⟩

theorem baseline (n : Nat) : BaselinePublicationTheorems n :=
  ⟨treeRefinement n, restrictedForestBijection n, avoidanceExtension n⟩

/-- A single named inverse pair preserves both inverse statistics and
the avoidance bit, and preserves component counts on the avoiding part. -/
theorem jointExtension (n : Nat) :
    ∃ (f : A n → B n) (g : B n → A n),
      (∀ p, g (f p) = p) ∧ (∀ q, f (g q) = q) ∧
      ∀ p : A n,
        inverseDescents p.val = inverseDescents (f p).val ∧
        inverseLeftToRightMinima p.val = inverseLeftToRightMinima (f p).val ∧
        (Avoids p.val [3,1,4,2] ↔ Avoids (f p).val [3,1,4,2]) ∧
        (Avoids p.val [3,1,4,2] → skewComponentCount p.val = skewComponentCount (f p).val) :=
  ⟨(extension n).forward,(extension n).backward,
    (extension n).left_inv,(extension n).right_inv,fun p =>
    ⟨trail_descents (extension_trace p),trail_records (extension_trace p),
      extension_clean p,extension_skew p⟩⟩

end Wilf

#print axioms Wilf.treeRefinement
#print axioms Wilf.restrictedForestBijection
#print axioms Wilf.avoidanceExtension
#print axioms Wilf.preservingBijection
#print axioms Wilf.baseline
#print axioms Wilf.jointExtension
