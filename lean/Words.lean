import Simulation
import GapListBridge
import FormalTarget
import InsertionStats

namespace Wilf
open History History.Geo

def word {n : Nat} (p : Permutation n) : Seq :=
  List.ofFn (fun i : Fin n => p.read i.val)

def gapAt (w : Seq) (i : Nat) : Cut := (w.take i, w.drop i)

def indices (n : Nat) := List.ofFn (fun i : Fin n => i)
def grow {n : Nat} (p : Permutation n) (g : Fin (n+1)) :=
  insertPermutation p g.val (Nat.le_of_lt_succ g.isLt)

variable {n i : Nat}

@[simp] theorem word_length (p : Permutation n) : (word p).length = n := by simp [word]

theorem word_read (p : Permutation n) (i) (h : i < (word p).length) :
    (word p)[i] = p.read i := List.getElem_ofFn h

theorem word_some {p : Permutation n} {i a} :
    (word p)[i]? = some a ↔ i < n ∧ p.read i = a := by
  by_cases h : i < n <;> simp [word,h]

theorem word_take {p : Permutation n} {a g} (hg : g ≤ n) :
    a ∈ (word p).take g ↔ ∃ i, i < g ∧ p.read i = a := by
  rw [mem_take_iff]
  simp only [word_some]
  exact ⟨fun ⟨i,hi,_,e⟩ => ⟨i,hi,e⟩,fun ⟨i,hi,e⟩ => ⟨i,hi,Nat.lt_of_lt_of_le hi hg,e⟩⟩

theorem word_drop {p : Permutation n} {a g} :
    a ∈ (word p).drop g ↔ ∃ i, g ≤ i ∧ i < n ∧ p.read i = a := by
  rw [mem_drop_iff]
  simp only [word_length,word_some]
  exact ⟨fun ⟨i,hi,h,_,e⟩ => ⟨i,hi,h,e⟩,fun ⟨i,hi,h,e⟩ => ⟨i,hi,h,h,e⟩⟩

theorem ofFn_map {α β : Type} (f : Fin n → α) (g : α → β) :
    (List.ofFn f).map g = List.ofFn (fun i => g (f i)) := by
  apply List.ext_getElem <;> simp

theorem map_indices {α : Type} (f : Fin n → α) : (indices n).map f = List.ofFn f :=
  ofFn_map _ _

theorem gaps_ofFn (w : Seq) :
    gaps w = List.ofFn (fun i : Fin (w.length+1) => gapAt w i.val) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [gaps, ih, List.ofFn_succ (f := fun i : Fin ((a::w).length+1) =>
      gapAt (a::w) i.val), ofFn_map]
    congr 1
    apply congrArg List.ofFn
    funext g
    simp [link,gapAt]

theorem gaps_word (p : Permutation n) :
    gaps (word p) = (indices (n+1)).map fun g => gapAt (word p) g.val := by
  rw [gaps_ofFn, map_indices, word_length]

theorem take_length (p : Permutation n) (g : Fin (n+1)) :
    ((word p).take g.val).length = g.val := by
  rw [List.length_take,word_length,Nat.min_eq_left (Nat.le_of_lt_succ g.isLt)]

theorem word_grow (p : Permutation n) (g : Fin (n+1)) :
    word (grow p g) = (word p).take g.val ++ n :: (word p).drop g.val := by
  apply List.ext_getElem
  · rw [word_length, List.length_append,take_length,List.length_cons,
      List.length_drop,word_length]
    omega
  intro i hi hj
  rw [word_read, grow, insertPermutation_read, List.getElem_append]
  split
  next h =>
    rw [List.getElem_take, word_read]
    rw [take_length] at h
    exact if_pos h
  next h =>
    rw [take_length] at h
    simp only [insert,h,↓reduceIte]
    have hg := g.isLt
    by_cases he : i = g.val
    · subst i
      simp only [take_length, Nat.sub_self, List.getElem_cons_zero, ↓reduceIte]
    · rw [if_neg he]
      have eq : i - ((word p).take g.val).length = i - (g.val + 1) + 1 := by
        rw [take_length]; omega
      simp only [eq, List.getElem_cons_succ, List.getElem_drop, word_read]
      congr 1
      omega

def Main (m : Side) (p : Permutation n) : Prop :=
  match m with
  | .A => Avoids p [2,1,4,3] ∧ Avoids p [2,4,6,1,3,5]
  | .B => Avoids p [2,4,1,3]

def Clean (p : Permutation n) : Prop := Avoids p [3,1,4,2]

def Good (m : Side) (r : Bool) (p : Permutation n) : Prop :=
  Main m p ∧ (r = true → Clean p)

theorem Main.empty (m : Side) (p : Permutation 0) : Main m p := by
  cases m <;> simp [Main,Avoids,contains2143_iff,contains246135_iff,contains2413_iff,
    Has2143,Has246135,Has2413]

theorem Good.empty (m : Side) (r : Bool) (p : Permutation 0) : Good m r p := by
  refine ⟨Main.empty m p,fun _ => ?_⟩
  simp [Clean,Avoids,contains3142_iff,Has3142]


theorem word2143 (p : Permutation n) (g : Nat) :
    Ok2143 ((word p).take g) ((word p).drop g) ↔
      ¬ ∃ i j k, i < j ∧ j < g ∧ g ≤ k ∧ k < n ∧
        p.read j < p.read i ∧ p.read i < p.read k := by
  classical
  apply Classical.not_not.symm.trans
  rw [not_ok2143_take_drop]
  apply not_congr
  simp only [GapWitness2143,word_length,word_some]
  constructor
  · rintro ⟨i,j,k,a,b,c,h1,h2,h3,h4,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,hx,hy⟩
    exact ⟨i,j,k,h1,h2,h3,h4,hx,hy⟩
  · rintro ⟨i,j,k,h1,h2,h3,h4,hx,hy⟩
    exact ⟨i,j,k,_,_,_,h1,h2,h3,h4,⟨by omega,rfl⟩,⟨by omega,rfl⟩,⟨h4,rfl⟩,hx,hy⟩

theorem word2413 (p : Permutation n) (g : Nat) :
    Ok2413 ((word p).take g) ((word p).drop g) ↔
      ¬ ∃ i j k, i < g ∧ g ≤ j ∧ j < k ∧ k < n ∧
        p.read j < p.read i ∧ p.read i < p.read k := by
  classical
  apply Classical.not_not.symm.trans
  rw [not_ok2413_take_drop]
  apply not_congr
  simp only [GapWitness2413,word_length,word_some]
  constructor
  · rintro ⟨i,j,k,a,b,c,h1,h2,h3,h4,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,hx,hy⟩
    exact ⟨i,j,k,h1,h2,h3,h4,hx,hy⟩
  · rintro ⟨i,j,k,h1,h2,h3,h4,hx,hy⟩
    exact ⟨i,j,k,_,_,_,h1,h2,h3,h4,⟨by omega,rfl⟩,⟨by omega,rfl⟩,⟨h4,rfl⟩,hx,hy⟩

theorem word3142 (p : Permutation n) (g : Nat) :
    Ok3142 ((word p).take g) ((word p).drop g) ↔
      ¬ ∃ i j k, i < j ∧ j < g ∧ g ≤ k ∧ k < n ∧
        p.read j < p.read k ∧ p.read k < p.read i := by
  classical
  apply Classical.not_not.symm.trans
  rw [not_ok3142_take_drop]
  apply not_congr
  simp only [GapWitness3142,word_length,word_some]
  constructor
  · rintro ⟨i,j,k,a,b,c,h1,h2,h3,h4,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,hx,hy⟩
    exact ⟨i,j,k,h1,h2,h3,h4,hx,hy⟩
  · rintro ⟨i,j,k,h1,h2,h3,h4,hx,hy⟩
    exact ⟨i,j,k,_,_,_,h1,h2,h3,h4,⟨by omega,rfl⟩,⟨by omega,rfl⟩,⟨h4,rfl⟩,hx,hy⟩

theorem word246135 (p : Permutation n) (g : Nat) :
    Ok246135 ((word p).take g) ((word p).drop g) ↔
      ¬ ∃ i j k l t, i < j ∧ j < g ∧ g ≤ k ∧ k < l ∧ l < t ∧ t < n ∧
        p.read k < p.read i ∧ p.read i < p.read l ∧
          p.read l < p.read j ∧ p.read j < p.read t := by
  classical
  apply Classical.not_not.symm.trans
  rw [not_ok246135_take_drop]
  apply not_congr
  simp only [GapWitness246135,word_length,word_some]
  constructor
  · rintro ⟨i,j,k,l,t,a,b,c,d,e,h1,h2,h3,h4,h5,h6,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,
      ⟨_,rfl⟩,⟨_,rfl⟩,hx,hy,hz,hu⟩
    exact ⟨i,j,k,l,t,h1,h2,h3,h4,h5,h6,hx,hy,hz,hu⟩
  · rintro ⟨i,j,k,l,t,h1,h2,h3,h4,h5,h6,hx,hy,hz,hu⟩
    exact ⟨i,j,k,l,t,_,_,_,_,_,h1,h2,h3,h4,h5,h6,⟨by omega,rfl⟩,⟨by omega,rfl⟩,
      ⟨by omega,rfl⟩,⟨by omega,rfl⟩,⟨h6,rfl⟩,hx,hy,hz,hu⟩

theorem main_grow (m : Side) (p : Permutation n) (g : Fin (n+1)) :
    Main m (grow p g) ↔ Main m p ∧
      Basic m ((word p).take g.val) ((word p).drop g.val) := by
  cases m with
  | A =>
    simp only [Main,grow,insertPermutation_avoidsA_iff,Basic,word2143,word246135,and_assoc]
  | B =>
    simp only [Main,grow,insertPermutation_avoidsB_iff,Basic,word2413]

theorem clean_grow (p : Permutation n) (g : Fin (n+1)) :
    Clean (grow p g) ↔ Clean p ∧ Ok3142 ((word p).take g.val) ((word p).drop g.val) := by
  simp only [Clean,grow,insertPermutation_avoids3142_iff,word3142]

theorem good_grow (m : Side) (r : Bool) (p : Permutation n) (g : Fin (n+1)) :
    Good m r (grow p g) ↔ Good m r p ∧
      Eligible m r 0 ((word p).take g.val) ((word p).drop g.val) := by
  cases r <;> simp [Good,main_grow,clean_grow,Eligible,guard_zero] <;> grind

end Wilf

#print axioms Wilf.good_grow
