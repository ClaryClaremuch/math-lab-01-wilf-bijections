import Front

namespace History.State

theorem segment_zero (m r) (k : Test) :
    segment m r (lab r) 0 k = k 1 ⊞ nonempty m r false (incl r k) := by
  have e : incl r k 0 = k 1 := by cases r <;> rfl
  rw [← e, ← whole_decomp]
  unfold segment whole
  cases m with
  | A => rw [base, walk_inner _ _ (.init 0) _ _ rfl]; cases r <;> rfl
  | B => rw [base, walk_inner _ _ (.node 0) _ _ rfl]; cases r <;> rfl

theorem dist_zero (r) (k : Test) : (machine r).D 0 k = (machine r).Q k := by
  change walk (pos .A r) _ (init 0 start) = _
  rw [walk_inner _ _ (.init 0) _ _ rfl]
  rfl

theorem live_bump (m r) {s} (hs : live m s) : lab r (bump s) = lab r s + 1 := by
  cases s with
  | empty => cases hs
  | frame tag q =>
    cases tag with
    | pad => cases hs
    | _ => cases r <;> rfl

theorem clean_lab (m r t) (k : Test) :
    walk (clean m r) (fun v => k (lab r v)) (base m (t+1) start) =
      segment m r (lab r) t (inc k) := by
  have e : base m (t+1) start = bump (base m t start) := by cases m <;> rfl
  rw [e, walk_clean]
  apply walk_congr _ _ (live_pos m r) (live_base _ _ _)
  exact fun _ hs => congrArg k (live_bump m r hs)

theorem clean_dist (r t) (k : Test) :
    walk (clean .A r) (fun v => k (tailDist v)) (init (t+1) start) =
      (machine r).D t k := by
  change walk _ _ (bump (init t start)) = _
  rw [walk_clean]
  apply walk_congr _ _ (live_pos .A r) (live_base _ _ _)
  intro s hs
  cases s with
  | empty => cases hs
  | frame tag q => cases tag <;> rfl

def positiveA : State → Prop
  | .frame (.init (_+1)) _ | .frame (.mark (_+1)) _ => True
  | _ => False

theorem positiveA_step (r s) (hs : positiveA s) (p) (hp : p ∈ pos .A r s) :
    positiveA p.2 := by
  cases s with
  | empty => cases hs
  | frame t q =>
    rw [pos_frame, List.mem_append] at hp
    rcases hp with hp|hp
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hp
      cases t with
      | init i | mark i => cases i <;> exact hs
      | _ => cases hs
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hp
      cases t with
      | init | mark => exact True.intro
      | _ => cases hs

theorem last_A {s} (hs : positiveA s) :
    last s = [(.up, mark 1 (anchors (tailDist s)))] := by
  cases s with
  | empty => cases hs
  | frame t q =>
    cases t with
    | init i | mark i => cases i with
      | zero => cases hs
      | succ => rfl
    | _ => cases hs

theorem split_perm (m r s) : (pos m r s).Perm (clean m r s ++ last s) := by
  rw [pos_split]

theorem segment_A (r t) (f : State → Series) :
    walk (pos .A r) f (init (t+1) start) =
      walk (clean .A r) f (init (t+1) start) ⊞
        (machine r).D (t+1) (fun e => up (walk (graph .A r false)
          (fun v => f (mark 1 v)) (anchors e))) := by
  rw [walk_last _ _ _ (split_perm .A r)]
  apply congrArg (plus _)
  apply walk_congr _ _ (positiveA_step r) (show positiveA (init (t+1) start) from trivial)
  intro s hs
  rw [last_A hs, one_single, walk_single]

theorem dist_succ (r t) (k : Test) : (machine r).D (t+1) k =
    (machine r).D t k ⊞ (machine r).D (t+1) (fun e => up ((machine r).J e k)) := by
  change walk (pos .A r) (fun v => k (tailDist v)) (init (t+1) start) = _
  rw [segment_A, clean_dist]
  rfl

theorem K_succ (r t) (k : Test) : (machine r).K (t+1) k =
    (machine r).K t (inc k) ⊞ (machine r).D (t+1)
      (fun e => up ((machine r).H e (inc (incl r k)))) := by
  change walk (pos .A r) (fun v => k (lab r v)) (init (t+1) start) = _
  have hc := clean_lab .A r t k
  rw [base] at hc
  rw [segment_A, hc]
  cases r <;> rfl


theorem W_expand (r t) (k : Test) : (machine r).W (t+1) k =
    (machine r).W t (inc k) ⊞
      (machine r).W t (constT ((machine r).B (incl r k))) := by
  change walk (pos .B r) (fun v => k (lab r v)) (base .B (t+1) start) = _
  rw [walk_first _ _ _ (split_perm .B r), clean_lab]
  apply congrArg (plus _)
  change walk (clean .B r) _ (bump (node t start)) = _
  rw [walk_clean]
  apply walk_congr _ _ (live_pos .B r) (live_base _ _ _)
  intro s hs
  cases s with
  | empty => cases hs
  | frame tag q =>
    cases tag with
    | node j =>
      change one [(.up, node 0 (node 0 start))] _ = (machine r).B (incl r k)
      rw [one_single, walk_inner _ _ (.node 0) _ _ rfl]
      cases r <;> rfl
    | _ => cases hs

theorem W_power (r t) (s : Series) :
    (machine r).W t (constT s) = (machine r).pow (t+1) s := by
  have hb : Regular (machine r).B := regular_nonempty _ _ _
  have he (s : Series) : incl r (constT s) = constT s := by cases r <;> rfl
  induction t generalizing s with
  | zero =>
    change segment .B r (lab r) 0 (constT s) = _
    rw [segment_zero, he]
    rfl
  | succ t ih =>
    rw [W_expand, he, show inc (constT s) = constT s from rfl, ih, ih]
    exact (iter_add hb (t+1) s ((machine r).B (constT s))).symm

theorem W_succ (r t) (k : Test) : (machine r).W (t+1) k =
    (machine r).W t (inc k) ⊞
      (machine r).pow (t+1) ((machine r).B (incl r k)) := by
  rw [W_expand, W_power]

theorem laws (r) : (machine r).Laws where
  regA := regular_nonempty _ _ _
  regB := regular_nonempty _ _ _
  regQ := walk_regular _ _ _
  regD _ := walk_regular _ _ _
  regK _ := walk_regular _ _ _
  regH _ := walk_regular _ _ _
  regJ _ := walk_regular _ _ _
  regW _ := walk_regular _ _ _
  posB := nonempty_posB r
  Qconst := ordinary_const r
  lastA := nonempty_last .A r false
  lastB := nonempty_last .B r false
  lastQ := last_dist r
  lastH0 := H_zero r
  lastHS := H_succ r
  lastJ0 := J_zero r
  lastJS := J_succ r
  D0 := dist_zero r
  DS := dist_succ r
  K0 := segment_zero .A r
  KS := K_succ r
  W0 := segment_zero .B r
  WS := W_succ r

theorem nonempty_equal (r g) : nonempty .A r g = nonempty .B r g := by
  cases g with
  | false => exact (laws r).normalize.1
  | true =>
    exact (laws r).marked (regular_nonempty .A r true) (regular_nonempty .B r true)
      (nonempty_last .A r true) (nonempty_last .B r true)

/-- Exact equality on arbitrary direction/reset words and terminal labels,
for the two families of insertion automata, including empty walks. -/
theorem machine_equal (r g : Bool) (k : Test) :
    walk (graph .A r g) (fun s => k (lab r s)) start =
      walk (graph .B r g) (fun s => k (lab r s)) start := by
  change whole .A r g (lab r) k = whole .B r g (lab r) k
  rw [whole_decomp, whole_decomp, nonempty_equal]

end History.State

#print axioms History.State.laws
#print axioms History.State.machine_equal
