import Real

namespace History.Geo

inductive Align {S T : Type} (rel : S → T → Prop) : Edges S → Edges T → Prop
  | nil : Align rel [] []
  | cons {a s t xs ys} (h : rel s t) (rest : Align rel xs ys) :
      Align rel ((a,s)::xs) ((a,t)::ys)

namespace Align
variable {S T : Type} {rel rel' : S → T → Prop} {xs x' : Edges S} {ys y' : Edges T}

theorem append (h : Align rel xs ys) (g : Align rel x' y') :
    Align rel (xs++x') (ys++y') := by
  induction h with
  | nil => exact g
  | cons he _ ih => exact .cons he ih

theorem lift (h : Align rel xs ys) (f : S → S) (g : T → T)
    (hl : ∀ a s t, (a,s) ∈ xs → rel s t → rel' (f s) (g t)) :
    Align rel' (liftE f xs) (liftE g ys) := by
  induction h with
  | nil => exact .nil
  | @cons a s t xs ys h _ ih =>
    exact .cons (hl a s t (by simp) h) (ih (fun a s t hm => hl a s t (by simp [hm])))

theorem sum (h : Align rel xs ys) (a : Letter) (f : S → Nat) (g : T → Nat)
    (he : ∀ s t, rel s t → f s = g t) : acc f a xs = acc g a ys := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [acc,he _ _ h,ih]

end Align

noncomputable def move (z : Nat) (g : Bool) (N : Nat) (q : Cut) : Letter × Seq :=
  (if g ∧ q.1 = [] then (if z = 0 ∧ q.2 = [] then .first else .reset)
    else direction z q.1 q.2, q.1 ++ N::q.2)

noncomputable def phys (m : Side) (r : Bool) (z : Nat) (g : Bool) (N : Nat) (w : Seq) :=
  (pick (Eligible m r z) (gaps w)).map (move z g N)

noncomputable def localMoves (m : Side) (r : Bool) (z N : Nat) (xs : List Cut) :=
  (pick (Eligible m r z) xs).map (move z false N)

open History.State
variable {m : Side} {r g keep : Bool} {z Z x N M a : Nat}
  {l s p t u v w : Seq} {q : State} {tag : Tag}

theorem move_local (z N l s) :
    move z false N (l,s) = (direction z l s, l++N::s) := by simp [move]

theorem local_nil (m r z N) : localMoves m r z N [] = [] := rfl
theorem local_append (m r z N xs ys) :
    localMoves m r z N (xs++ys) = localMoves m r z N xs ++ localMoves m r z N ys := by
  simp [localMoves,pick_append]

theorem phys_cons (m r z g N w) :
    phys m r z g N w = move z g N ([],w) :: localMoves m r z N (posGaps w) := by
  unfold phys localMoves
  rw [gaps_start, pick_yes (q := ([],w)) (front_ok m r z w), List.map_cons]
  congr 1
  apply List.map_congr_left
  rintro ⟨l,s⟩ hm
  have hn := (mem_pos.mp (mem_pick.mp hm).1).2
  simp [move,hn]

theorem dir_empty (z : Nat) : direction z [] [] = if 0 < z then .down else .up := by
  by_cases h : 0 < z <;> simp [direction, Wins, Below, h]

theorem dir_nonempty (z x w) : direction z [] (x::w) = .down := by
  have hw : Wins z [] (x::w) := .inr ⟨x,by simp,by simp [Below]⟩
  simp [direction, hw]

theorem Real.front_edge (h : Real r m z w q) (g N) :
    move z g N ([],w) = (frontLetter g q,N::w) := by
  cases h with
  | nilA z =>
    cases g <;> cases z <;> simp [move,dir_empty,frontLetter,isStart]
  | nilB => cases g <;> simp [move,dir_empty,frontLetter,isStart]
  | pad | init | mark | node =>
    cases g <;> simp [move,dir_nonempty,frontLetter,isStart]

theorem Real.withFront (h : Real r m z w q) (hz : z ≤ N) (hw : Below N w)
    (hp : Align (Real r m z) (localMoves m r z N (posGaps w)) (pos m r q)) :
    Align (Real r m z) (phys m r z g N w) (graph m r g q) := by
  rw [phys_cons,h.front_edge]
  exact .cons (h.front hz hw) hp

theorem phys_mem {a : Letter} (hm : (a, w) ∈ phys m r z g N u) : ∃ l s, u = l++s ∧ w = l++N::s := by
  obtain ⟨⟨l,s⟩,hp,he⟩ := List.mem_map.mp hm
  exact ⟨l,s,mem_gaps.mp (mem_pick.mp hp).1,(congrArg Prod.snd he).symm⟩

theorem Interior.lift (hi : Interior m r z Z p u v)
    (hyp : Align (Real r m Z) (phys m r Z false N u) (graph m r false q))
    (hl : ∀ l s t, u = l ++ s → Real r m Z (l ++ N::s) t →
      Real r m z (p ++ ((l ++ N::s) ++ v)) (frame tag t)) :
    Align (Real r m z) (localMoves m r z N (inner p u v))
      (liftE (frame tag) (graph m r false q)) := by
  let f := fun w => p ++ (w ++ v)
  have eq : localMoves m r z N (inner p u v) = liftE f (phys m r Z false N u) := by
    unfold localMoves inner phys liftE
    rw [pick_map (G := Eligible m r Z) (by
      rintro ⟨l,s⟩ hm
      exact hi.ok l s (mem_gaps.mp hm)), List.map_map,List.map_map]
    apply List.map_congr_left
    rintro ⟨l,s⟩ hm
    have hdir := hi.dir l s (mem_gaps.mp (mem_pick.mp hm).1)
    simp only [Function.comp_apply, link, move_local, hdir, f, List.append_assoc,
      List.cons_append]
  rw [eq]
  apply hyp.lift f (frame tag)
  intro a w t hw ht
  obtain ⟨l,s,hu,rfl⟩ := phys_mem hw
  exact hl l s t hu ht


theorem bottom_aux (xs : List Cut)
    (hc : cascade (fun c => slots m r z false c.1 c.2) xs)
    (he : ∀ l s, (l,s) ∈ xs → direction z l s = .up ∧
      Real r m z (l++N::s) (cut tag q (count m r z false l s))) :
    Align (Real r m z) (xs.map (move z false N))
      ((List.range xs.length).reverse.map fun i => (.up, cut tag q i)) := by
  induction xs with
  | nil => exact .nil
  | cons c xs ih =>
    obtain ⟨l,s⟩ := c
    obtain ⟨hdir,hr⟩ := he l s (by simp)
    rw [cascade] at hc
    have hl : count m r z false l s = xs.length := congrArg List.length hc.1.symm
    rw [hl] at hr
    rw [List.map_cons,move_local,hdir,List.length_cons,List.range_succ,List.reverse_append]
    exact .cons hr (ih hc.2 fun l s h => he l s (by simp [h]))

theorem lower_lift (hz : z ≤ x) (hv : Below x v) (hd : ((x::p)++v).Nodup)
    (hw : width tag = count m r z keep (x::p) v)
    (he : ∀ l s, v = l ++ s → (keep = false → l ≠ []) →
      Terminal m r z ((x::p)++l) s →
      Real r m z (((x::p)++l)++N::s) (cut tag q (count m r z false ((x::p)++l) s))) :
    Align (Real r m z) (localMoves m r z N (bounds keep (x::p) v)) (bottoms tag q) := by
  unfold localMoves bottoms
  rw [slots_iff hz hv hd,hw]
  apply bottom_aux _ (cascade_slots _ _ _ _ _ _)
  intro a b h
  obtain ⟨hc,ht⟩ := mem_pick.mp h
  obtain ⟨l,s,e,hne,eq⟩ := mem_bounds.mp hc
  cases eq
  subst v
  exact ⟨dir_lower hz hv.right,he l _ rfl hne ht⟩

theorem lift_init (hz : z ≤ x) (hu : Above x u) (hv : Below x v)
    (hq : Real r .A 0 u q) (hd : ((x::u)++v).Nodup)
    (hN : Below N ((x::u)++v)) :
    Align (Real r .A z) (localMoves .A r z N (later (x::u) v))
      (bottoms (.init (count .A r z false (x::u) v)) q) := by
  apply lower_lift (keep := false) hz hv hd rfl
  intro l s e hne ht
  subst v
  have hd' : (((x::u)++l)++s).Nodup := by simpa using hd
  have hN' : Below N (((x::u)++l)++s) := by simpa using hN
  have hlo : ∃ c ∈ u++l, c < x := by
    obtain ⟨a,l,rfl⟩ := List.exists_cons_of_ne_nil (hne rfl)
    exact ⟨a,by simp,hv.left.hd⟩
  exact Real.toMark hz hN'.left (List.nodup_append.mp hd').1 hlo hv.right
    (hq.run.init hu hv.left) ht

theorem lift_mark (hz : z ≤ x) (f : Fence x M u w) (hv : Below x v)
    (hq : Real r .A M u q) (hd : ((x::u)++(w++M::v)).Nodup)
    (hN : Below N ((x::u)++(w++M::v))) :
    Align (Real r .A z) (localMoves .A r z N (inner (((x::u)++w)++[M]) v []))
      (bottoms (.mark (count .A r z true (((x::u)++w)++[M]) v)) q) := by
  have hd0 : ((((x::u)++w)++[M])++v).Nodup := by simpa using hd
  apply lower_lift (p := ((u++w)++[M])) (keep := true) hz hv hd0 rfl
  intro l s e _ ht
  subst v
  have hd' : ((x::u++(w++M::l))++s).Nodup := by simpa using hd
  have hN' : Below N ((x::u++(w++M::l))++s) := by simpa using hN
  have hlo : ∃ c ∈ u++(w++M::l), c < x := by
    obtain ⟨a,ha,hx⟩ := f.witness
    exact ⟨a,by simp [ha],hx⟩
  have ht' : Terminal .A r z (x::u++(w++M::l)) s := by simpa using ht
  have hm := Real.toMark hz hN'.left (List.nodup_append.mp hd').1 hlo hv.right
    (f.run hv.left hq.lead) ht'
  simpa [cut] using hm

theorem lift_node (h : Block r x p u v) (hd : ((x::p)++(u++v)).Nodup)
    (hN : Below N ((x::p)++(u++v))) :
    Align (Real r .B 0) (localMoves .B r 0 N (later ((x::p)++u) v))
      (bottoms (.node (count .B r 0 false ((x::p)++u) v)) q) := by
  have hd0 : (((x::p)++u)++v).Nodup := by simpa using hd
  apply lower_lift (p := p++u) (keep := false) (Nat.zero_le _) h.below hd0 rfl
  intro l s e hne ht
  subst v
  have hN' : Below N (((x::(p++u))++l)++s) := by simpa using hN
  exact Real.toNode (hne rfl) h.below.left h.below.right hN'.left ht

end History.Geo
