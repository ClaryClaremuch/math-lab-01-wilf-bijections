import Combinators

namespace History.Data

/-- The identities are simultaneous, to allow a guarded recursive call
on a word in any one of the other modes. -/
structure Results (d : Data) (n : Nat) : Prop where
  AB : Agree n d.A d.B
  KK : ∀ t, Agree n (d.K t) (d.W t)
  DD : ∀ t, Agree n (d.D t) (fun k => d.pow t (d.Q k))
  QQ : Agree n d.Q (fun k => k 0 ⊞ d.R (d.Q (inc k)))
  ZZ : Agree n d.Z d.B
  YY : ∀ k, Same n (d.Y k) (d.R (d.Q k))

namespace Laws
variable {d : Data} {n : Nat} (l : d.Laws) (h : Results d n)
include l h

theorem nextZ (k : Test) : Same (n+1) (d.Z k) (d.B k) := by
  rw [l.Zsplit, l.Bpiece k]
  apply Same.add
  · let f : Test := fun e => match e with
      | 0 => up (k 1)
      | i+1 => up (d.H i (inc (incl d.r k)))
    have hf : ∀ i, f i [] = 0 := by intro i; cases i <;> rfl
    exact (h.QQ.delay l.regQ l.regQrhs f hf).trans
      ((Same.refl _ _).add (l.Rstep (h.ZZ (incl d.r k))))
  · exact (h.ZZ.delay l.regZ l.regB _ (fun _ => rfl)).trans
      (l.regB.causal fun i => (h.KK (i-1) (inc k)).step _)

theorem nextY (k : Test) : Same (n+1) (d.Y k) (d.R (d.Q k)) := by
  rw [l.Ysplit]
  apply Same.trans _ (l.Rstep (h.QQ k)).symm
  rw [l.Radd]
  have shape : d.R (k 0) ⊞ d.R (d.R (d.Q (inc k))) =
      (up (k 0) ⊞ d.R (d.R (d.Q (inc k)))) ⊞
        d.B (fun j => dn (d.pow (j-1) (d.C (k 0)))) := by
    have he : d.B (fun j => dn (d.pow (j-1) (d.C (k 0)))) =
        d.B (fun j => dn (d.pow j (k 0))) := by
      apply l.posB
      intro i
      rfl
    rw [he]
    let z := d.R (d.R (d.Q (inc k)))
    change (up (k 0) ⊞ d.B _) ⊞ z = (up (k 0) ⊞ z) ⊞ d.B _
    funext w
    simp only [plus]
    omega
  rw [shape]
  apply Same.add
  · let f : Test := fun e => match e with
      | 0 => up (k 0)
      | i+1 => up (d.J i (inc k))
    have hf : ∀ i, f i [] = 0 := by intro i; cases i <;> rfl
    exact (h.QQ.delay l.regQ l.regQrhs f hf).trans
      ((Same.refl _ _).add (l.Rstep (h.YY (inc k))))
  · apply Same.trans (h.ZZ.delay l.regZ l.regB _ (fun _ => rfl))
    apply l.regB.causal
    intro i
    apply Same.step
    apply Same.trans (h.DD (i-1) (constT (k 0)))
    apply iter_causal l.regB
    rw [l.Qconst]
    exact (Same.refl _ _).add (h.AB _)

theorem nextD (t : Nat) (k : Test) : Same (n+1) (d.D t k) (d.pow t (d.Q k)) := by
  induction t with
  | zero => exact Same.of_eq (l.D0 _)
  | succ t ih =>
    rw [l.DS]
    apply Same.trans _ (Same.of_eq (l.pow_succ t (d.Q k)))
    apply Same.add ih
    apply Same.trans ((h.DD (t+1)).delay (l.regD _) (l.regB.withIter _ l.regQ) _
      (fun _ => rfl))
    exact iter_causal l.regB _ (l.nextY h k)

theorem nextA (k : Test) : Same (n+1) (d.A k) (d.B k) := by
  rw [l.lastA, l.lastB]
  apply Same.add ((h.KK 0 k).step _)
  exact (h.AB.delay l.regA l.regB _ (fun _ => rfl)).trans
    (l.regB.causal fun i => (h.KK i k).step _)

theorem nextQ (k : Test) : Same (n+1) (d.Q k) (k 0 ⊞ d.R (d.Q (inc k))) := by
  rw [l.lastQ k]
  apply Same.add (Same.refl _ _)
  apply Same.add ((h.DD 0 (inc k)).step _)
  exact (h.AB.delay l.regA l.regB _ (fun _ => rfl)).trans
    (l.regB.causal fun i => (h.DD i (inc k)).step _)

theorem nextK (t : Nat) (k : Test) : Same (n+1) (d.K t k) (d.W t k) := by
  induction t generalizing k with
  | zero =>
    rw [l.K0, l.W0]
    exact (Same.refl _ _).add (l.nextA h _)
  | succ t ih =>
    rw [l.KS, l.WS]
    apply Same.add (ih _)
    apply Same.trans (l.nextD h (t+1) _)
    exact iter_causal l.regB _ (l.nextZ h (incl d.r k))

omit h in
theorem results (m : Nat) : Results d m := by
  induction m with
  | zero =>
    exact ⟨fun _ => Same.empty _ _, fun _ _ => Same.empty _ _, fun _ _ => Same.empty _ _,
      fun _ => Same.empty _ _, fun _ => Same.empty _ _, fun _ => Same.empty _ _⟩
  | succ m ih =>
    exact ⟨l.nextA ih, l.nextK ih, l.nextD ih, l.nextQ ih, l.nextZ ih, l.nextY ih⟩

omit h in
theorem normalize : d.A = d.B ∧ d.K = d.W := by
  constructor
  · exact funext fun k => Same.all fun m => (l.results m).AB k
  · exact funext fun t => funext fun k => Same.all fun m => (l.results m).KK t k

omit h in
/-- Mark every global front reset, leaving local resets unmarked. -/
theorem marked {U V : Kernel} (u : Regular U) (v : Regular V)
    (ul : ∀ k, U k = emit .first (d.K 0 k) ⊞ U (fun t => emit .reset (d.K t k)))
    (vl : ∀ k, V k = emit .first (d.W 0 k) ⊞ V (fun t => emit .reset (d.W t k))) :
    U = V := by
  have ii (m : Nat) : Agree m U V := by
    induction m with
    | zero => exact fun _ => Same.empty _ _
    | succ m ih =>
      intro k
      rw [ul k, vl k, l.normalize.2]
      exact (Same.refl _ _).add (ih.delay u v _ (fun _ => rfl))
  exact funext fun k => Same.all fun m => ii m k

end Laws
end History.Data

#print axioms History.Data.Laws.normalize
#print axioms History.Data.Laws.marked
