import Series

/- The same cancellation-free equations cover full and restricted
   histories. The parameter r selects the restricted label rule. -/
namespace History

structure Data where
  r : Bool
  A : Kernel
  B : Kernel
  Q : Kernel
  D : Nat → Kernel
  K : Nat → Kernel
  W : Nat → Kernel
  H : Nat → Kernel
  J : Nat → Kernel

namespace Data
variable (d : Data)

abbrev C := total d.B
abbrev pow := iterate d.C

/-- Weight of a tree piece, ignoring its label. -/
def R (s : Series) : Series := up s ⊞ d.B (fun t => dn (d.pow t s))

/-- Subsidiary label and distance evaluations. -/
def Z (k : Test) : Series := d.Q (fun e => up (d.H e (inc k)))
def Y (k : Test) : Series := d.Q (fun e => up (d.J e k))

structure Laws : Prop where
  regA : Regular d.A
  regB : Regular d.B
  regQ : Regular d.Q
  regD : ∀ t, Regular (d.D t)
  regK : ∀ t, Regular (d.K t)
  regH : ∀ t, Regular (d.H t)
  regJ : ∀ t, Regular (d.J t)
  regW : ∀ t, Regular (d.W t)
  posB : ∀ {k g : Test}, (∀ i, k (i+1) = g (i+1)) → d.B k = d.B g
  Qconst : ∀ s, d.Q (constT s) = s ⊞ d.A (constT s)
  lastA : ∀ k, d.A k = up (d.K 0 k) ⊞ d.A (fun t => dn (d.K t k))
  lastB : ∀ k, d.B k = up (d.W 0 k) ⊞ d.B (fun t => dn (d.W t k))
  lastQ : ∀ k, d.Q k =
    k 0 ⊞ (up (d.D 0 (inc k)) ⊞ d.A (fun t => dn (d.D t (inc k))))
  lastH0 : ∀ k, d.H 0 k = k 0 ⊞ d.H 0 (fun t => dn (d.K t k))
  lastHS : ∀ i k, d.H (i+1) k =
    d.H i (fixed d.r k) ⊞ d.H (i+1) (fun t => dn (d.K t k))
  lastJ0 : ∀ k, d.J 0 k = k 0 ⊞ d.H 0 (fun t => dn (d.D t (constT (k 0))))
  lastJS : ∀ i k, d.J (i+1) k =
    d.J i (inc k) ⊞ d.H (i+1) (fun t => dn (d.D t (constT (k 0))))
  D0 : ∀ k, d.D 0 k = d.Q k
  DS : ∀ t k, d.D (t+1) k = d.D t k ⊞ d.D (t+1) (fun e => up (d.J e k))
  K0 : ∀ k, d.K 0 k = k 1 ⊞ d.A (incl d.r k)
  KS : ∀ t k, d.K (t+1) k =
    d.K t (inc k) ⊞ d.D (t+1) (fun e => up (d.H e (inc (incl d.r k))))
  W0 : ∀ k, d.W 0 k = k 1 ⊞ d.B (incl d.r k)
  WS : ∀ t k, d.W (t+1) k =
    d.W t (inc k) ⊞ d.pow (t+1) (d.B (incl d.r k))

/- Last-reset normal forms for the unmarked family. -/
namespace Laws
variable {d : Data} (l : d.Laws)
include l

theorem Wconst (t) (s : Series) : d.W t (constT s) = d.pow (t+1) s := by
  induction t with
  | zero =>
    rw [l.W0]
    cases h : d.r <;> rfl
  | succ t ih =>
    rw [l.WS]
    change d.W t (constT s) ⊞ d.pow (t+1) (d.B (incl d.r (constT s))) = _
    rw [ih]
    have h : incl d.r (constT s) = constT s := by cases d.r <;> rfl
    rw [h]
    exact (iter_add l.regB (t+1) s (d.B (constT s))).symm

theorem Bconst (s : Series) : d.B (constT s) = d.R (d.C s) := by
  rw [l.lastB]
  have h : (fun t => dn (d.W t (constT s))) = (fun t => dn (d.pow (t+1) s)) :=
    funext fun t => congrArg dn (l.Wconst t s)
  rw [h, l.Wconst]
  rfl

theorem Radd (s t : Series) : d.R (s ⊞ t) = d.R s ⊞ d.R t := by
  unfold R
  have h : (fun j => dn (d.pow j (s ⊞ t))) =
      (fun j => dn (d.pow j s) ⊞ dn (d.pow j t)) := by
    funext j
    rw [show d.pow j (s ⊞ t) = _ from iter_add l.regB j s t]
    exact emit_plus _ _ _
  rw [h, l.regB.add, show up (s ⊞ t) = up s ⊞ up t from emit_plus _ _ _]
  exact plus_swap _ _ _ _

theorem Rstep {n s t} (h : Same n s t) : Same (n+1) (d.R s) (d.R t) :=
  (h.step _).add (l.regB.causal (fun j => (iter_causal l.regB j h).step _))

theorem RC (s : Series) : d.C (d.R s) = d.R (d.C s) := by
  apply Same.all
  intro n
  induction n with
  | zero => exact Same.empty _ _
  | succ n ih =>
    change Same _ (d.R s ⊞ d.B (constT (d.R s))) (d.R (s ⊞ d.B (constT s)))
    rw [l.Bconst, l.Radd, l.Bconst]
    exact (Same.refl _ _).add (l.Rstep ih)

theorem pow_succ (t) (s : Series) :
    d.pow t s ⊞ d.pow (t+1) (d.R s) = d.pow (t+1) s := by
  change d.pow t s ⊞ d.pow t (d.C (d.R s)) = d.pow t (s ⊞ d.B (constT s))
  rw [l.RC, show d.B (constT s) = _ from l.Bconst s]
  exact (iter_add l.regB t _ _).symm

theorem Bpiece (k : Test) :
    d.B k = (up (k 1) ⊞ d.R (d.B (incl d.r k))) ⊞
        d.B (fun t => dn (d.W (t-1) (inc k))) := by
  rw [l.lastB k, l.W0]
  let a := d.B (incl d.r k)
  have h : d.B (fun t => dn (d.W t k)) =
      d.B (fun t => dn (d.pow t a)) ⊞ d.B (fun t => dn (d.W (t-1) (inc k))) := by
    rw [← l.regB.add]
    apply l.posB
    intro i
    rw [l.WS]
    simp only [Nat.add_sub_cancel]
    have comm (x y : Series) : x ⊞ y = y ⊞ x :=
      funext fun w => Nat.add_comm _ _
    rw [comm (d.W i _)]
    exact emit_plus _ _ _
  rw [h, show up (k 1 ⊞ a) = up (k 1) ⊞ up a from emit_plus _ _ _]
  change (up (k 1) ⊞ up a) ⊞ (d.B _ ⊞ d.B _) =
    (up (k 1) ⊞ (up a ⊞ d.B _)) ⊞ d.B _
  simp only [plus_assoc, a]

end Laws
end Data
end History
