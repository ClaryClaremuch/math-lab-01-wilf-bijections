import Trail
import Statistics

namespace Wilf
open History History.Geo

def emptyP : Permutation 0 where
  values := id
  inverse := id
  inverse_values _ := rfl
  values_inverse _ := rfl

def children {n : Nat} (p : Permutation n) : List (Permutation (n+1)) :=
  (indices (n+1)).map (grow p)

def perms : (n : Nat) → List (Permutation n)
  | 0 => [emptyP]
  | n+1 => (perms n).flatMap children

def sumOn {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | a::xs, f => f a + sumOn xs f

namespace sumOn
variable {α β : Type} {xs : List α} {f g : α → Nat}

theorem add (xs : List α) (f g : α → Nat) :
    sumOn xs f + sumOn xs g = sumOn xs (fun x => f x + g x) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [sumOn,sumOn,sumOn,← ih]; omega

theorem congr (h : ∀ a, f a = g a) : sumOn xs f = sumOn xs g := by rw [funext h]

theorem append (xs ys : List α) (f) : sumOn (xs ++ ys) f = sumOn xs f + sumOn ys f := by
  induction xs with
  | nil => simp [sumOn]
  | cons a xs ih => rw [List.cons_append,sumOn,sumOn,ih,Nat.add_assoc]

theorem flatMap (xs : List α) (j : α → List β) (f) :
    sumOn (xs.flatMap j) f = sumOn xs (fun a => sumOn (j a) f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons,append,ih,sumOn]

theorem map (xs : List α) (j : α → β) (f) :
    sumOn (xs.map j) f = sumOn xs (fun a => f (j a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons,sumOn,ih,sumOn]

theorem zero (xs : List α) : sumOn xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [sumOn,ih]

theorem ite (P : Prop) [Decidable P] (xs : List α) (f : α → Nat) :
    (if P then sumOn xs f else 0) = sumOn xs (fun a => if P then f a else 0) := by
  by_cases h : P <;> simp [h,zero]

end sumOn

open Classical in
noncomputable def chooseList {α : Type} (xs : List α) (P : α → Prop) :=
  xs.filter fun x => decide (P x)

theorem mem_choose {α : Type} {xs : List α} {P : α → Prop} {x : α} :
    x ∈ chooseList xs P ↔ x ∈ xs ∧ P x := by simp [chooseList]

theorem choose_congr {α : Type} {P Q : α → Prop} (xs : List α)
    (h : ∀ x, P x ↔ Q x) : chooseList xs P = chooseList xs Q := by
  rw [show P = Q from funext fun x => propext (h x)]

open Classical in
theorem sum_one {α : Type} (xs : List α) (P : α → Prop) :
    sumOn xs (fun x => if P x then 1 else 0) = (chooseList xs P).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [sumOn,ih]
    by_cases h : P a <;> simp [chooseList,h,Nat.add_comm]

variable {n : Nat} {m : Side} {r : Bool}

open Classical in
theorem acc_choices {α : Type} (a : Letter) (f : Seq → Nat) (F : Pred)
    (mk : Cut → Letter × Seq) (gap : α → Cut) (xs : List α) :
    acc f a ((pick F (xs.map gap)).map mk) = sumOn xs (fun i =>
      if F (gap i).1 (gap i).2 ∧ (mk (gap i)).1 = a then f (mk (gap i)).2 else 0) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons,sumOn]
    by_cases h : F (gap i).1 (gap i).2
    · rw [pick_yes h,List.map_cons]
      generalize he : mk (gap i) = e
      obtain ⟨b,t⟩ := e
      rw [acc,ih]
      simp only [h,true_and]
    · rw [pick_no h,ih]
      simp [h]

open Classical in
theorem acc_actual (a : Letter) (f : Seq → Nat) (m r) (p : Permutation n) :
    acc f a (actual m r true (word p)) = sumOn (indices (n+1)) (fun g =>
      if Eligible m r 0 ((word p).take g.val) ((word p).drop g.val) ∧
          (move 0 true n (gapAt (word p) g.val)).1 = a
      then f (word (grow p g)) else 0) := by
  unfold actual phys
  rw [word_length,gaps_word,acc_choices]
  apply sumOn.congr
  intro i
  rw [word_grow]
  rfl

open Classical in
noncomputable def terminal (P : Nat → Prop) : Test :=
  fun j w => if w = [] ∧ P j then 1 else 0

noncomputable def value (m : Side) (r : Bool) (P : Nat → Prop) (w : Seq) : Series :=
  walk (actual m r true) (fun v => terminal P (weight m r 0 v)) w

open Classical in
noncomputable def share (m : Side) (r : Bool) (P : Nat → Prop)
    (u v : Word) (p : Permutation n) : Nat :=
  if Good m r p ∧ trail p = u then value m r P (word p) v else 0

theorem snoc_inj {a b : Letter} {u v : Word} : u++[a] = v++[b] ↔ u=v ∧ a=b := by
  constructor
  · intro he
    have h := congrArg List.reverse he
    simpa [and_comm] using h
  · rintro ⟨rfl,rfl⟩; rfl

theorem next_share (m r P u a v) (p : Permutation n) :
    share m r P u (a::v) p = sumOn (children p) (share m r P (u++[a]) v) := by
  classical
  have hstep : value m r P (word p) (a::v) =
      acc (fun t => value m r P t v) a (actual m r true (word p)) := by
    unfold value
    rw [walk]
    simp [terminal]
  unfold children
  rw [sumOn.map,share,hstep,acc_actual,sumOn.ite]
  apply sumOn.congr
  intro i
  simp only [share,good_grow,trail_grow,snoc_inj]
  split <;> split <;> grind


theorem transport (m r P) (u v : Word) (hu : u.length = n) :
    sumOn (perms n) (share m r P u v) = value m r P [] (u++v) := by
  induction n generalizing u v with
  | zero =>
    have eu := List.length_eq_zero_iff.mp hu
    subst u
    rw [perms,sumOn,sumOn,Nat.add_zero,share,if_pos ⟨Good.empty _ _ _,rfl⟩]
    rfl
  | succ n ih =>
    obtain ⟨a,u,rfl⟩ := snoc (show u ≠ [] by intro e; simp [e] at hu)
    have e : u.length = n := by simpa using hu
    rw [perms,sumOn.flatMap]
    have hs : (fun p : Permutation n => sumOn (children p) (share m r P (u++[a]) v)) =
        share m r P u (a::v) := funext fun p => (next_share _ _ _ _ _ _ p).symm
    rw [hs,ih u (a::v) e,List.append_assoc]
    rfl

noncomputable def level (n : Nat) (m : Side) (r : Bool) (u : Word) (P : Nat → Prop) :=
  chooseList (perms n) (fun p => Good m r p ∧ trail p = u ∧ P (weight m r 0 (word p)))

theorem level_walk (m r P) (u : Word) (hu : u.length = n) :
    (level n m r u P).length = value m r P [] u := by
  classical
  have h := transport m r P u [] hu
  rw [List.append_nil] at h
  rw [← h,level,← sum_one]
  apply sumOn.congr
  intro p
  simp only [share,value,walk,terminal,true_and]
  split <;> split <;> grind

theorem level_empty (m r P) (u : Word) (hu : u.length ≠ n) : level n m r u P = [] := by
  cases h : level n m r u P with
  | nil => rfl
  | cons a xs =>
    have he : a ∈ level n m r u P := by rw [h]; simp
    have ht := (mem_choose.mp he).2.2.1
    exact False.elim (hu (ht ▸ trail_length a))

/-- For every size and exact direction/record trace, the two classes
have equal counts under any common test on their terminal statistic. -/
theorem level_equal (n : Nat) (r : Bool) (u : Word) (P : Nat → Prop) :
    (level n .A r u P).length = (level n .B r u P).length := by
  by_cases hu : u.length = n
  · rw [level_walk _ _ _ u hu,level_walk _ _ _ u hu]
    exact congrFun (actual_equal r true (terminal P)) u
  · rw [level_empty _ _ _ u hu,level_empty _ _ _ u hu]

end Wilf

#print axioms Wilf.level_equal
