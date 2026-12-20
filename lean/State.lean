import Walk

namespace History

inductive Side where
  | A | B
  deriving DecidableEq, Repr

inductive Tag where
  | pad | init (t : Nat) | mark (j : Nat) | node (t : Nat)
  deriving DecidableEq, Repr

inductive State where
  | empty (hot : Bool)
  | frame (kind : Tag) (q : State)
  deriving DecidableEq, Repr

namespace State
abbrev start := empty false
abbrev hot := empty true
abbrev pad := frame .pad
abbrev init (i) := frame (.init i)
abbrev mark (j) := frame (.mark j)
abbrev node (i) := frame (.node i)

def anchors : Nat → State
  | 0 => hot
  | i+1 => pad (anchors i)

def h : State → Nat
  | .frame .pad q => h q + 1
  | _ => 0

def dist : State → Nat
  | .frame (.init _) q => dist q + 1
  | .frame (.mark _) q => h q + 1
  | .frame .pad q => dist q + 1
  | _ => 0

def tailDist : State → Nat
  | .frame (.init _) q => dist q
  | .frame (.mark _) q => h q
  | _ => 0

def lab (r : Bool) : State → Nat
  | .empty _ => 0
  | .frame .pad q => if r then 0 else lab r q + 1
  | .frame (.init t) q | .frame (.node t) q =>
      if r then t + 1 else lab r q + 1 + t
  | .frame (.mark j) q => if r then j else lab r q + 1 + j

def base : Side → Nat → State → State
  | .A => init
  | .B => node

def isStart : State → Bool
  | .empty false => true
  | _ => false

def frontLetter (global : Bool) (s : State) : Letter :=
  if global then (if isStart s then .first else .reset)
  else (if isStart s then .up else .down)

def front (m : Side) (r g : Bool) (s : State) : Letter × State :=
  (frontLetter g s, base m (lab r s) start)

def bump : State → State
  | .frame (.init t) q => init (t+1) q
  | .frame (.mark t) q => mark (t+1) q
  | .frame (.node t) q => node (t+1) q
  | s => s

def width : Tag → Nat
  | .pad => 0
  | .init t | .mark t | .node t => t

/-- The argument j counts remaining boundaries strictly to the right.
The A-side retains the boundary just used. -/
def cut (t : Tag) (q : State) (j : Nat) : State :=
  match t with
  | .init _ => mark (j+1) (anchors (dist q))
  | .mark _ => mark (j+1) (anchors (h q))
  | .node _ => node j (node 0 start)
  | .pad => q

def bottoms (t : Tag) (q : State) : Edges State :=
  (List.range (width t)).reverse.map fun j => (.up, cut t q j)

def pos (m : Side) (r : Bool) : Graph State
  | .empty _ => []
  | .frame t q =>
      liftE (frame t) (front m r false q :: pos m r q) ++ bottoms t q

def graph (m : Side) (r g : Bool) : Graph State :=
  fun s => front m r g s :: pos m r s

theorem pos_frame (m r t q) : pos m r (frame t q) =
    liftE (frame t) (graph m r false q) ++ bottoms t q := by rfl

theorem pos_zero (m r t q) (hw : width t = 0) :
    pos m r (frame t q) = liftE (frame t) (graph m r false q) := by
  simp [pos_frame, bottoms, hw]

def clean (m : Side) (r : Bool) : Graph State
  | .frame (.init (t+1)) q => liftE bump (pos m r (init t q))
  | .frame (.mark (t+1)) q => liftE bump (pos m r (mark t q))
  | .frame (.node (t+1)) q => liftE bump (pos m r (node t q))
  | s => pos m r s

def last : Graph State
  | .frame t q => if width t = 0 then [] else [(.up, cut t q 0)]
  | .empty _ => []

theorem clean_bump (m r s) : clean m r (bump s) = liftE bump (pos m r s) := by
  cases s with
  | empty _ => rfl
  | frame t q =>
    cases t with
    | pad =>
      change pos m r (frame .pad q) = _
      rw [pos_zero _ _ _ _ rfl]
      simp only [liftE, List.map_map]
      rfl
    | _ => rfl

theorem bottom_expand (t t' : Tag) (q)
    (ht : width t' = width t + 1)
    (hj : ∀ j, cut t' q (j+1) = bump (cut t q j)) :
    bottoms t' q = liftE bump (bottoms t q) ++ [(.up, cut t' q 0)] := by
  unfold bottoms liftE
  rw [ht, List.range_succ_eq_map, List.reverse_cons, List.map_append, List.map_reverse]
  simp only [List.map_map, List.map_cons, List.map_nil, Function.comp_def, hj,
    Nat.succ_eq_add_one, List.map_reverse]

theorem pos_split (m r s) : pos m r s = clean m r s ++ last s := by
  cases s with
  | empty _ => rfl
  | frame t q =>
    cases t with
    | pad => exact (List.append_nil _).symm
    | init i | mark i | node i =>
      cases i with
      | zero => exact (List.append_nil _).symm
      | succ i =>
        simp only [clean, last, width, Nat.succ_ne_zero, if_false, pos_frame]
        first
        | rw [bottom_expand (.init i) (.init (i+1)) q rfl (fun _ => rfl)]
        | rw [bottom_expand (.mark i) (.mark (i+1)) q rfl (fun _ => rfl)]
        | rw [bottom_expand (.node i) (.node (i+1)) q rfl (fun _ => rfl)]
        simp only [liftE, List.map_append, List.map_map, List.append_assoc]
        rfl

theorem graph_split (m r g s) :
    (graph m r g s).Perm (pos m r s ++ [front m r g s]) := by
  change ([front m r g s] ++ pos m r s).Perm _
  exact List.perm_append_comm

theorem walk_clean (m r k s) :
    walk (clean m r) k (bump s) = walk (pos m r) (fun v => k (bump v)) s :=
  walk_embed _ _ _ (clean_bump m r) _ _

theorem walk_inner (m r t q k) (hw : width t = 0) :
    walk (pos m r) k (frame t q) = walk (graph m r false) (fun v => k (frame t v)) q :=
  walk_embed _ _ _ (fun v => pos_zero m r t v hw) _ _

theorem walk_single (m r q k) :
    walk (clean m r) k (mark 1 q) =
      walk (graph m r false) (fun v => k (mark 1 v)) q := by
  change walk (clean m r) k (bump (mark 0 q)) = _
  rw [walk_clean, walk_inner m r (.mark 0) _ _ rfl]
  rfl

end State
end History
