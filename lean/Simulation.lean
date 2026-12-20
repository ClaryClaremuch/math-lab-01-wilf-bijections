import Transitions
import Segments

namespace History.Geo
open State

variable {m : Side} {r g : Bool} {z N : Nat} {w : Seq} {q : State}

theorem Real.simulate (h : Real r m z w q) (hd : w.Nodup) (hz : z ≤ N) (hw : Below N w) :
    Align (Real r m z) (phys m r z g N w) (graph m r g q) := by
  induction h generalizing g with
  | nilA => exact (Real.nilA _).withFront hz hw .nil
  | nilB => exact Real.nilB.withFront hz hw .nil
  | @pad a z u q ha hu hq ih =>
    apply (Real.pad ha hu hq).withFront hz hw
    rw [pos_cons,pos_zero _ _ .pad _ rfl]
    apply (pad_int r ha hu).lift (ih (List.nodup_cons.mp hd).2 hz hw.tail)
    intro l s t e ht
    subst u
    rw [List.append_nil]
    exact .pad ha (hu.ins hw.hd) ht
  | @init z x u v q hx hu hv hq ih =>
    apply (Real.init hx hu hv hq).withFront hz hw
    rw [pos_init, local_append, pos_frame _ _ (.init _)]
    apply Align.append _ (lift_init hx hu hv hq hd hw)
    have hdu := (List.nodup_cons.mp (List.nodup_append.mp hd).1).2
    apply (init_int r hx hu hv).lift (ih hdu (Nat.zero_le _) hw.left.tail)
    intro l s t e ht
    subst u
    have child := Real.init hx (hu.ins hw.left.hd) hv ht
    have hcount := count_ins (l := x::l) (s := s) .A r false hz hw.right
    change count .A r z false (x::(l++N::s)) v = _ at hcount
    rw [hcount] at child
    exact child
  | @mark z x M u w v q hx f hv hq ih =>
    apply (Real.mark hx f hv hq).withFront hz hw
    rw [pos_mark,local_append,local_append, pos_frame _ _ (.mark _)]
    have dead : localMoves .A r z N ((posGaps w).map (link (x::u) (M::v))) = [] := by
      unfold localMoves
      rw [middle_dead f (fun h => h.1)]
      rfl
    rw [dead,List.nil_append]
    apply Align.append _ (lift_mark hx f hv hq hd hw)
    have hdu := (List.nodup_cons.mp (List.nodup_append.mp hd).1).2
    have hn := hw.right.right.hd
    apply (f.interior r hx hv).lift (ih hdu (Nat.le_of_lt hn) hw.left.tail)
    intro l s t e ht
    subst u
    have child := Real.mark hx (f.ins hn) hv ht
    have hc := count_insert_inside (l := l) (s := s) .A r true [x] (w++[M]) hz
      hw.right.right.tail
    simp only [List.append_assoc,List.cons_append,List.nil_append] at hc child ⊢
    rw [hc] at child
    exact child
  | @node x p u v q hb hq ih =>
    apply (Real.node hb hq).withFront hz hw
    rw [pos_plain,local_append,local_append,pos_frame _ _ (.node _)]
    have dead : localMoves .B r 0 N ((before p (u++v)).map (link [x] [])) = [] := by
      unfold localMoves
      rw [early_dead hb (fun h => h)]
      rfl
    rw [dead,List.nil_append]
    apply Align.append _ (lift_node hb hd hw)
    have hdu := (List.nodup_append.mp (List.nodup_append.mp hd).2.1).1
    apply hb.interior.lift (ih hdu hz hw.right.left)
    intro l s t e ht
    subst u
    have child := Real.node (hb.ins hw.left) ht
    have hc := count_ins (l := (x::p)++l) (s := s) .B r false hz hw.right.right
    simp only [List.append_assoc] at hc
    rw [hc] at child
    exact child

theorem inserted_nodup {l s : Seq} (hd : (l++s).Nodup) (hw : Below N (l++s)) :
    (l++N::s).Nodup := by
  obtain ⟨hl,hs,h⟩ := List.nodup_append.mp hd
  refine List.nodup_append.mpr ⟨hl,List.nodup_cons.mpr ⟨hw.right.not_mem (Nat.le_refl _),hs⟩,?_⟩
  intro a ha b hb
  rcases List.mem_cons.mp hb with rfl|hb
  · exact Nat.ne_of_lt (hw.left _ ha)
  · exact h a ha b hb

theorem inserted_bound {l s : Seq} (hw : Below N (l++s)) :
    Below (N+1) (l++N::s) :=
  (hw.left.mono (Nat.le_succ _)).append
    ((hw.right.mono (Nat.le_succ _)).cons (Nat.lt_succ_self _))

theorem phys_inv {a : Letter} {v : Seq} (hd : w.Nodup) (hw : Below N w)
    (hm : (a,v) ∈ phys m r z g N w) :
    v.Nodup ∧ Below (N+1) v ∧ v.length = w.length+1 := by
  obtain ⟨l,s,rfl,rfl⟩ := phys_mem hm
  exact ⟨inserted_nodup hd hw,inserted_bound hw,by simp; omega⟩

noncomputable def actual (m : Side) (r g : Bool) : Graph Seq :=
  fun w => phys m r 0 g w.length w

theorem simulate_walk (h : Real r m 0 w q) (hd : w.Nodup) (hw : Below w.length w)
    (g) (k : Test) :
    walk (actual m r g) (fun v => k (weight m r 0 v)) w =
      walk (graph m r g) (fun t => k (lab r t)) q := by
  let P := fun v t => Real r m 0 v t ∧ v.Nodup ∧ Below v.length v
  apply walk_rel _ _ _ _ P _ _ ⟨h,hd,hw⟩
  · exact fun _ _ hv => congrArg k hv.1.label
  · intro v t hv a f j step
    have he := hv.1.simulate (g := g) hv.2.1 (Nat.zero_le _) hv.2.2
    generalize hg : phys m r 0 g v.length v = xs at he
    change acc f a (phys m r 0 g v.length v) = _
    rw [hg]
    have bound : ∀ p ∈ xs, p.2.Nodup ∧ Below p.2.length p.2 := by
      rintro ⟨b,u⟩ hu
      rw [← hg] at hu
      obtain ⟨hn,hb,hl⟩ := phys_inv hv.2.1 hv.2.2 hu
      exact ⟨hn,by change Below u.length u; rw [hl]; exact hb⟩
    generalize graph m r g t = ys at he ⊢
    clear hg
    induction he with
    | nil => rfl
    | @cons b u s xs ys he _ ih =>
      have e := step _ _ ⟨he,bound (b,u) (by simp)⟩
      rw [acc,acc,e,ih (fun p hp => bound p (by simp [hp]))]

theorem realize (m r g) (k : Test) :
    walk (actual m r g) (fun v => k (weight m r 0 v)) [] =
      walk (graph m r g) (fun t => k (lab r t)) start := by
  have h : Real r m 0 [] start := by
    cases m with
    | A => exact .nilA 0
    | B => exact .nilB
  exact simulate_walk h (by simp) (by simp [Below]) g k

/-- Equality on lists built by legal physical maximum insertions. -/
theorem actual_equal (r g) (k : Test) :
    walk (actual .A r g) (fun v => k (weight .A r 0 v)) [] =
      walk (actual .B r g) (fun v => k (weight .B r 0 v)) [] := by
  rw [realize, realize, machine_equal]

end History.Geo

#print axioms History.Geo.Real.simulate
#print axioms History.Geo.actual_equal
