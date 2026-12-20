import State
import Agreement

namespace History.State

def whole (m : Side) (r g : Bool) (v : State → Nat) : Kernel :=
  fun k => walk (graph m r g) (fun t => k (v t)) start

def nonempty (m : Side) (r g : Bool) : Kernel :=
  fun k => emit (frontLetter g start)
    (walk (graph m r g) (fun t => k (lab r t)) (base m 0 start))

def segment (m : Side) (r : Bool) (v : State → Nat) (j : Nat) : Kernel :=
  fun k => walk (pos m r) (fun t => k (v t)) (base m j start)

def aux (r : Bool) (v : State → Nat) (e : Nat) : Kernel :=
  fun k => walk (graph .A r false) (fun t => k (v t)) (anchors e)

def machine (r : Bool) : Data where
  r := r
  A := nonempty .A r false
  B := nonempty .B r false
  Q := whole .A r false dist
  D := segment .A r tailDist
  K := segment .A r (lab r)
  W := segment .B r (lab r)
  H := aux r (lab r)
  J := aux r h

theorem regular_nonempty (m r g) : Regular (nonempty m r g) :=
  (walk_regular _ _ _).prefixLetter _

theorem whole_decomp (m r g) (k : Test) :
    whole m r g (lab r) k = k 0 ⊞ nonempty m r g k := by
  unfold whole nonempty
  rw [walk_unfold]
  change k 0 ⊞ one [front m r g start] _ = _
  rw [one_single]
  rfl

theorem ordinary_const (r : Bool) (s : Series) :
    (machine r).Q (constT s) = s ⊞ (machine r).A (constT s) :=
  whole_decomp .A r false (constT s)

def live (m : Side) : State → Prop
  | .frame (.init _) _ | .frame (.mark _) _ => m = .A
  | .frame (.node _) _ => m = .B
  | _ => False

theorem live_base (m t q) : live m (base m t q) := by cases m <;> rfl

theorem live_pos (m r s) (hs : live m s) (p) (hp : p ∈ pos m r s) :
    live m p.2 := by
  cases s with
  | empty => cases hs
  | frame t q =>
    rw [pos_frame, List.mem_append] at hp
    rcases hp with hp|hp
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hp
      cases t <;> exact hs
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hp
      cases t with
      | pad => cases hs
      | _ => exact hs

theorem live_graph (m r g s) (hs : live m s) (p) (hp : p ∈ graph m r g s) :
    live m p.2 := by
  rcases List.mem_cons.mp hp with he|he
  · subst p; exact live_base _ _ _
  · exact live_pos _ _ _ hs p he

theorem nonempty_posB (r) {k f : Test} (h : ∀ i, k (i+1) = f (i+1)) :
    (machine r).B k = (machine r).B f := by
  unfold machine nonempty
  apply congrArg (emit _)
  apply walk_congr _ _ (live_graph .B r false) (live_base _ _ _)
  intro t ht
  cases t with
  | empty => cases ht
  | frame tag q =>
    cases tag with
    | node i =>
      simp only [lab]
      cases r
      · simpa only [Bool.false_eq_true, if_false, Nat.add_right_comm] using h (lab false q + i)
      · exact h i
    | _ => cases ht

theorem prefix_stop (m r g) (k : Test) (f : Series) :
    walk (graph m r g) (fun t => if isStart t then f else k (lab r t)) start =
      f ⊞ nonempty m r g k := by
  rw [walk_unfold]
  change f ⊞ one [front m r g start] _ = _
  rw [one_single]
  unfold nonempty
  apply congrArg (plus f)
  apply congrArg (emit _)
  apply walk_congr _ _ (live_graph m r g) (live_base _ _ _)
  intro t ht
  cases t with
  | empty => cases ht
  | frame => rfl

theorem cut_reset (m r g) (k : State → Series) (s) :
    walk (graph m r g) k s =
      walk (pos m r) k s ⊞ walk (graph m r g) (fun t =>
        emit (frontLetter g t) (walk (pos m r) k (base m (lab r t) start))) s := by
  rw [walk_last (graph m r g) (pos m r) (fun v => [front m r g v]) (graph_split m r g)]
  simp only [one_single, front]

theorem whole_last (m r g) (k : State → Series) :
    walk (graph m r g) k start = k start ⊞
      (emit (frontLetter g start) (walk (pos m r) k (base m 0 start)) ⊞
        nonempty m r g (fun j => emit (if g then .reset else .down)
          (walk (pos m r) k (base m j start)))) := by
  rw [cut_reset, walk_const _ _ _ rfl, ← prefix_stop]
  have e : (fun t => emit (frontLetter g t) (walk (pos m r) k (base m (lab r t) start))) =
      (fun t => if isStart t then emit (frontLetter g start) (walk (pos m r) k (base m 0 start))
        else emit (if g then .reset else .down) (walk (pos m r) k (base m (lab r t) start))) := by
    funext t
    cases t with
    | empty b => cases b <;> cases g <;> rfl
    | frame => cases g <;> rfl
  rw [e]

theorem nonempty_last (m r g) (k : Test) :
    nonempty m r g k =
      emit (frontLetter g start) (segment m r (lab r) 0 k) ⊞
        nonempty m r g (fun j => emit (if g then .reset else .down)
          (segment m r (lab r) j k)) := by
  have e := whole_last m r g (fun t => k (lab r t))
  change whole m r g (lab r) k = k 0 ⊞ _ at e
  rw [whole_decomp] at e
  funext w
  exact Nat.add_left_cancel (congrFun e w)


theorem seg_dist (r j) (k : Test) :
    segment .A r dist j k = (machine r).D j (inc k) := by
  apply walk_congr _ _ (live_pos .A r) (live_base _ _ _)
  intro t ht
  cases t with
  | empty => cases ht
  | frame tag q =>
    cases tag with
    | init | mark => rfl
    | _ => cases ht

theorem seg_h (r j) (k : Test) :
    segment .A r h j k = (machine r).D j (constT (k 0)) := by
  apply walk_congr _ _ (live_pos .A r) (live_base _ _ _)
  intro t ht
  cases t with
  | empty => cases ht
  | frame tag q =>
    cases tag with
    | init | mark => rfl
    | _ => cases ht

theorem last_dist (r) (k : Test) : (machine r).Q k =
    k 0 ⊞ (up ((machine r).D 0 (inc k)) ⊞
      (machine r).A (fun j => dn ((machine r).D j (inc k)))) := by
  change walk _ _ start = _
  rw [whole_last]
  change k 0 ⊞ (up (segment .A r dist 0 k) ⊞
      (machine r).A (fun j => dn (segment .A r dist j k))) = _
  simp only [seg_dist]

theorem not_start (m r g s) (_hs : isStart s = false) p
    (hp : p ∈ graph m r g s) : isStart p.2 = false := by
  rcases List.mem_cons.mp hp with he|he
  · subst p; cases m <;> rfl
  · cases s with
    | empty => cases he
    | frame t q =>
      rw [pos_frame, List.mem_append] at he
      rcases he with he|he
      · obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
        rfl
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
        cases t with
        | pad => simp [width] at hv
        | _ => rfl

theorem anchors_not_start (e) : isStart (anchors e) = false := by cases e <;> rfl

theorem aux_last (r v e) (k : Test) :
    aux r v e k = walk (pos .A r) (fun t => k (v t)) (anchors e) ⊞
      aux r (lab r) e (fun j => dn (segment .A r v j k)) := by
  unfold aux
  rw [cut_reset]
  apply congrArg (plus _)
  apply walk_congr _ _ (not_start .A r false) (anchors_not_start _)
  intro t ht
  simp only [frontLetter, ht, Bool.false_eq_true, if_false]
  rfl

theorem H_zero (r) (k : Test) :
    (machine r).H 0 k = k 0 ⊞ (machine r).H 0 (fun j => dn ((machine r).K j k)) := by
  change aux _ _ _ _ = _
  rw [aux_last, walk_const _ _ _ rfl]
  rfl

theorem H_succ (r i) (k : Test) : (machine r).H (i+1) k =
    (machine r).H i (fixed r k) ⊞
      (machine r).H (i+1) (fun j => dn ((machine r).K j k)) := by
  change aux _ _ (i+1) _ = _
  rw [aux_last, anchors, walk_inner _ _ .pad _ _ rfl]
  cases r <;> rfl

theorem J_zero (r) (k : Test) : (machine r).J 0 k =
    k 0 ⊞ (machine r).H 0 (fun j => dn ((machine r).D j (constT (k 0)))) := by
  change aux _ _ _ _ = _
  rw [aux_last, walk_const _ _ _ rfl]
  simp only [seg_h]
  rfl

theorem J_succ (r i) (k : Test) : (machine r).J (i+1) k =
    (machine r).J i (inc k) ⊞
      (machine r).H (i+1) (fun j => dn ((machine r).D j (constT (k 0)))) := by
  change aux _ _ (i+1) _ = _
  rw [aux_last, anchors, walk_inner _ _ .pad _ _ rfl]
  simp only [seg_h]
  rfl

end History.State
