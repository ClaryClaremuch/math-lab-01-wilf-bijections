import Slots

namespace History.Geo
open History.State

/-- A realization couples a concrete list to the dynamic state. The
natural parameter is the external threshold, zero for a whole word. -/
inductive Real (r : Bool) : Side → Nat → Seq → State → Prop where
  | nilA (z : Nat) : Real r .A z [] (.empty (decide (0 < z)))
  | nilB : Real r .B 0 [] start
  | pad {a z u q} (ha : a < z) (hu : Above a u) (hq : Real r .A z u q) :
      Real r .A z (a::u) (State.pad q)
  | init {z x u v q} (hz : z ≤ x) (hu : Above x u) (hv : Below x v)
      (hq : Real r .A 0 u q) :
      Real r .A z (x::u ++ v) (State.init (count .A r z false (x::u) v) q)
  | mark {z x M u w v q} (hz : z ≤ x) (f : Fence x M u w) (hv : Below x v)
      (hq : Real r .A M u q) :
      Real r .A z (x::u ++ (w ++ M::v))
        (State.mark (count .A r z true (((x::u)++w)++[M]) v) q)
  | node {x p u v q} (h : Block r x p u v) (hq : Real r .B 0 u q) :
      Real r .B 0 ((x::p) ++ (u++v))
        (State.node (count .B r 0 false ((x::p)++u) v) q)

variable {m : Side} {r g : Bool} {z x a b c N M : Nat}
  {l s p t u v w : Seq} {q : State}

theorem Real.label (h : Real r m z w q) : weight m r z w = lab r q := by
  induction h with
  | nilA | nilB => rfl
  | pad ha hu _ ih =>
    rw [weight_pad ha hu,ih]
    rfl
  | init hz hu hv _ ih =>
    rw [weight_init _ hz hu hv,ih]
    rfl
  | mark hz f hv _ ih =>
    rw [weight_mark _ hz f hv,ih]
    rfl
  | node h _ ih =>
    rw [weight_node h,ih]
    rfl

theorem Real.lead (h : Real r m z w q) : Lead z w (State.h q) := by
  induction h with
  | nilA | nilB => exact lead_empty _
  | pad ha _ _ ih => exact ih.pad ha
  | init hz | mark hz => exact lead_head hz
  | node => exact lead_head (Nat.zero_le _)

theorem Real.runAux (h : Real r m z w q) : m = .A → Run w (dist q) := by
  induction h with
  | nilA => exact fun _ => run_empty
  | nilB | node => intro h; cases h
  | pad _ hu _ ih => exact fun _ => (ih rfl).pad hu
  | init _ hu hv _ ih => exact fun _ => (ih rfl).init hu hv
  | mark _ f hv hq _ => exact fun _ => f.run hv hq.lead

theorem Real.run (h : Real r .A z w q) : Run w (dist q) := h.runAux rfl

theorem Real.bOrdinary (h : Real r .B z w q) : z = 0 := by cases h <;> rfl

theorem Real.anchor_chain (hm : 0 < M) (hi : Inc l) (hl : Below M l) :
    Real r .A M l (anchors l.length) := by
  induction l with
  | nil =>
    have h := Real.nilA (r := r) M
    rw [decide_eq_true hm] at h
    exact h
  | cons a l ih =>
    exact .pad hl.hd hi.fst (ih hi.tail hl.tail)

theorem Real.front (h : Real r m z w q) (hz : z ≤ N) (hw : Below N w) :
    Real r m z (N::w) (base m (lab r q) start) := by
  rw [← h.label, ← count_head m r hz hw]
  cases m with
  | A =>
    have e : Real r .A 0 [] start := Real.nilA 0
    exact .init hz (by simp [Above]) hw e
  | B =>
    have e := h.bOrdinary
    subst z
    exact .node (block_reset r hw) .nilB

theorem Real.toMark (hz : z ≤ x) (hm : Below N (x::s)) (hd : (x::s).Nodup)
    (hlo : ∃ c ∈ s, c < x) (hv : Below x v) (hr : Run (x::s) (a+1))
    (ht : Terminal .A r z (x::s) v) :
    Real r .A z ((x::s)++N::v)
      (State.mark (count .A r z false (x::s) v + 1) (anchors a)) := by
  obtain ⟨l,w,rfl,hl,hi,hb,f⟩ := hr.fence hlo hm hd
  have hn : z ≤ N := Nat.le_trans hz (Nat.le_of_lt hm.hd)
  have hnv : Below N v := hv.mono (Nat.le_of_lt hm.hd)
  have hc := count_insert_end (l := x::(l++w)) .A r true hn hnv
  rw [count_first ht] at hc
  have e := Real.mark hz f hv (Real.anchor_chain (r := r) (Nat.zero_lt_of_lt hm.hd) hi hb)
  rw [hl] at e
  rw [← hc]
  simpa only [List.cons_append, List.append_assoc] using e

theorem Real.toNode (hl : l ≠ []) (hx : Below x l) (hv : Below x v)
    (hn : Below N ((x::p)++l)) (ht : Terminal .B r 0 ((x::p)++l) v) :
    Real r .B 0 (((x::p)++l)++N::v)
      (State.node (count .B r 0 false ((x::p)++l) v) (State.node 0 start)) := by
  have g := Block.next hl hx hv hn ht
  have e : Real r .B 0 [N] (State.node 0 start) :=
    .node (block_reset r (show Below N [] from by simp [Below])) .nilB
  have h := Real.node g e
  have hev := hv.mono (Nat.le_of_lt hn.left.hd)
  rw [count_insert_end .B r false (Nat.zero_le _) hev] at h
  exact h

end History.Geo
