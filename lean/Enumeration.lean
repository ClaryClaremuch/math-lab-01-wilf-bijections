import Counts
import ParentUniqueBirch
import Reconstruct
import ListFiberIndex

namespace Wilf
open History
variable {n : Nat} {α β σ : Type}

theorem ofFn_distinct {f : Fin n → α} (h : Function.Injective f) :
    (List.ofFn f).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨i,e⟩ := List.mem_ofFn.mp hm
      exact Fin.succ_ne_zero i (h e)
    · exact ih fun _ _ e => Fin.succ_inj.mp (h e)

theorem flat_distinct {xs : List α} {f : α → List β} (h : xs.Nodup)
    (hf : ∀ a, (f a).Nodup) (he : ∀ a b y, y ∈ f a → y ∈ f b → a = b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hd := List.nodup_cons.mp h
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨hf _,ih hd.2,?_⟩
    intro x hx y hy eq
    subst y
    obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hy
    exact hd.1 ((he a b x hx hm).symm ▸ hb)

theorem grow_inj {p q : Permutation n} {g h : Fin (n+1)}
    (e : grow p g = grow q h) : p = q ∧ g = h := by
  have hh : (p,g) = (q,h) := WilfBirchDelete.insertInputMap_injective e
  exact Prod.mk.inj hh

theorem mem_children (p : Permutation n) (q : Permutation (n+1)) :
    q ∈ children p ↔ ∃ g, grow p g = q := by
  rw [children,map_indices,List.mem_ofFn]

theorem perms_distinct (n) : (perms n).Nodup := by
  induction n with
  | zero => simp [perms]
  | succ n ih =>
    rw [perms]
    apply flat_distinct ih
    · intro p
      rw [children,map_indices]
      exact ofFn_distinct fun _ _ h => (grow_inj h).2
    · intro p q y hp hq
      obtain ⟨g,he⟩ := (mem_children _ _).mp hp
      obtain ⟨j,hf⟩ := (mem_children _ _).mp hq
      exact (grow_inj (he.trans hf.symm)).1

theorem perms_complete (p : Permutation n) : p ∈ perms n := by
  induction n with
  | zero =>
    have e : p = emptyP := by
      apply permutation_eq_of_read_eq
      intro i
      simp [Permutation.read]
    simp [perms,e]
  | succ n ih =>
    rw [perms,List.mem_flatMap]
    exact ⟨deleteMaxPermutation p,ih _,(mem_children _ _).mpr
      ⟨maxPosition p,insert_deleteMax_reconstruct p⟩⟩

theorem choose_distinct {xs : List α} (h : xs.Nodup) (P : α → Prop) :
    (chooseList xs P).Nodup := h.sublist (List.filter_sublist)

abbrev Family (m : Side) (n : Nat) := {p : Permutation n // Main m p}

noncomputable def part (m : Side) (key : Permutation n → σ) (s : σ) :=
  chooseList (perms n) (fun p => Main m p ∧ key p = s)

noncomputable def baseIndex (m : Side) (key : Permutation n → σ) (s : σ) :
    FiniteIndex {p : Permutation n // Main m p ∧ key p = s} := by
  classical
  exact finiteIndexOfList (part m key s) _ (choose_distinct (perms_distinct n) _)
    (fun p => mem_choose.trans ⟨fun h => h.2,fun h => ⟨perms_complete p,h⟩⟩)

noncomputable def index (m : Side) (key : Permutation n → σ) (s : σ) :
    FiniteIndex (Fiber (fun p : Family m n => key p.val) s) where
  size := (part m key s).length
  index x := (baseIndex m key s).index ⟨x.val.val,x.val.property,x.property⟩
  decode i :=
    let p := (baseIndex m key s).decode i
    ⟨⟨p.val,p.property.1⟩,p.property.2⟩
  decode_index x := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun p : {p : Permutation n // Main m p ∧ key p = s} => p.val)
      ((baseIndex m key s).decode_index
      ⟨x.val.val,x.val.property,x.property⟩)
  index_decode i := (baseIndex m key s).index_decode i

noncomputable def byRank (f g : Permutation n → σ)
    (e : ∀ s, (part .A f s).length = (part .B g s).length) :
    InversePair (A n) (B n) :=
  matchFibersOfFiniteIndices (fun p : Family .A n => f p.val)
    (fun p : Family .B n => g p.val) (index .A f) (index .B g) e

theorem byRank_key (f g : Permutation n → σ)
    (e : ∀ s, (part .A f s).length = (part .B g s).length) (p : A n) :
    g ((byRank f g e).forward p).val = f p.val :=
  matchFibersOfFiniteIndices_preservesKey (fun p : Family .A n => f p.val)
    (fun p : Family .B n => g p.val) (index .A f) (index .B g) e p

end Wilf

#print axioms Wilf.perms_complete
#print axioms Wilf.perms_distinct
#print axioms Wilf.byRank_key
