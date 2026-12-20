import Std

/- Joint statistics for the Burstein–Pantone classes
   Clary Claremuch, Math Lab 01 research report, v1.1
   Distributed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).

   AI research, proofs and code by OpenAI Codex research agents.
   Verify with Lean 4.26.0 using lean -DwarningAsError=true Wilf.lean.
   Wilf.distributions, Wilf.result and the eight axiom reports are at the end.
   The source archive contains separate modules and the assembly script. -/

set_option maxHeartbeats 1500000

/- Series.lean -/
section

/- Natural-number continuation semantics for finite labelled paths. -/
namespace History

inductive Letter where
  | up | down | first | reset
  deriving DecidableEq, Repr, BEq

abbrev Word := List Letter
abbrev Series := Word → Nat
abbrev Test := Nat → Series
abbrev Kernel := Test → Series

def plus (s t : Series) : Series := fun w => s w + t w
infixl:65 " ⊞ " => plus
def emit (a : Letter) (s : Series) : Series
  | [] => 0
  | b :: w => if a = b then s w else 0

abbrev up := emit Letter.up
abbrev dn := emit Letter.down

theorem plus_assoc (s t u : Series) : s ⊞ t ⊞ u = s ⊞ (t ⊞ u) := by
  funext w
  exact Nat.add_assoc _ _ _

theorem plus_swap (s t u v : Series) :
    (s ⊞ t) ⊞ (u ⊞ v) = (s ⊞ u) ⊞ (t ⊞ v) := by
  funext w
  simp only [plus]
  omega

theorem emit_plus (a : Letter) (s t : Series) :
    emit a (s ⊞ t) = emit a s ⊞ emit a t := by
  funext w
  cases w with
  | nil => rfl
  | cons b w => by_cases h : a = b <;> simp [emit, h, plus]

def Same (n : Nat) (s t : Series) := ∀ w : Word, w.length < n → s w = t w
def Agree (n : Nat) (F G : Kernel) := ∀ k, Same n (F k) (G k)

namespace Same

variable {s t u v : Series} {n m : Nat}

theorem refl (n : Nat) (s : Series) : Same n s s := fun _ _ => rfl
theorem of_eq (e : s = t) : Same n s t := by subst t; exact refl _ _
theorem empty (s t : Series) : Same 0 s t := fun _ h => False.elim (Nat.not_lt_zero _ h)
theorem symm (h : Same n s t) : Same n t s := fun w e => (h w e).symm
theorem trans (h : Same n s t) (g : Same n t u) : Same n s u :=
  fun w e => (h w e).trans (g w e)
theorem mono (h : Same n s t) (mn : m ≤ n) : Same m s t :=
  fun w e => h w (Nat.lt_of_lt_of_le e mn)
theorem add (h : Same n s t) (g : Same n u v) : Same n (s ⊞ u) (t ⊞ v) :=
  fun w e => by simp only [plus, h w e, g w e]
theorem step (h : Same n s t) (a : Letter) :
    Same (n+1) (emit a s) (emit a t) := by
  intro w hw
  cases w with
  | nil => rfl
  | cons b w =>
    have := h w (Nat.lt_of_succ_lt_succ hw)
    simp only [emit, this]

theorem all (h : ∀ n, Same n s t) : s = t := by
  funext w
  exact h (w.length+1) w (Nat.lt_succ_self _)
end Same

def after (k : Test) (a : Letter) : Test := fun x w => k x (w ++ [a])

/-- A kernel is additive in its continuation, reads no future letters, and
can set aside a final letter when it is forced into the continuation. -/
structure Regular (F : Kernel) : Prop where
  add : ∀ (k g : Test), F (fun i => k i ⊞ g i) = F k ⊞ F g
  causal : ∀ {n : Nat} {k g : Test}, (∀ i, Same n (k i) (g i)) → Same n (F k) (F g)
  suffix : ∀ {k : Test}, (∀ i, k i [] = 0) → ∀ (w : Word) (a : Letter),
    F k (w ++ [a]) = F (after k a) w

theorem Regular.zero {F} (hf : Regular F) {k : Test} (h : ∀ i, k i [] = 0) :
    F k [] = 0 := by
  let z : Test := fun _ _ => 0
  have eqn : F z = F z ⊞ F z := hf.add z z
  have eq0 : F z [] = 0 := by
    have e := congrFun eqn []
    simp only [plus] at e
    omega
  have he : ∀ i, Same 1 (k i) (z i) := by
    intro i w hw
    cases w with
    | nil => exact h i
    | cons a l => simp at hw
  exact (hf.causal he [] (by decide)).trans eq0

theorem snoc {w : Word} (h : w ≠ []) : ∃ a v, w = v ++ [a] := by
  induction w with
  | nil => contradiction
  | cons x xs ih =>
    by_cases e : xs = []
    · exact ⟨x, [], by rw [e]; rfl⟩
    obtain ⟨a,v,he⟩ := ih e
    exact ⟨a,x::v,by rw [he]; rfl⟩

theorem Agree.delay {F G : Kernel} {n} (h : Agree n F G)
    (hf : Regular F) (hg : Regular G) (k : Test) (hk : ∀ i, k i [] = 0) :
    Same (n+1) (F k) (G k) := by
  intro w hw
  cases w with
  | nil => exact (hf.zero hk).trans (hg.zero hk).symm
  | cons x xs =>
    have hn : x :: xs ≠ [] := List.cons_ne_nil _ _
    obtain ⟨a,w,hw'⟩ := snoc hn
    rw [hw'] at hw ⊢
    rw [hf.suffix hk, hg.suffix hk]
    apply h
    simpa using hw

def constT (s : Series) : Test := fun _ => s
def inc (k : Test) : Test := fun i => k (i+1)
def incl (r : Bool) (k : Test) : Test := fun i => if r then k 1 else k (i+1)
def fixed (r : Bool) (k : Test) : Test := fun i => if r then k 0 else k (i+1)

theorem fixed_inc (r : Bool) (k : Test) :
    fixed r (inc k) = inc (incl r k) := by cases r <;> rfl

def total (F : Kernel) (s : Series) : Series := s ⊞ F (constT s)

def iterate (C : Series → Series) : Nat → Series → Series
  | 0, s => s
  | t+1, s => iterate C t (C s)

theorem total_add {F} (hf : Regular F) (s t : Series) :
    total F (s ⊞ t) = total F s ⊞ total F t := by
  unfold total
  rw [show F (constT (s ⊞ t)) = F (constT s) ⊞ F (constT t) from hf.add (constT s) (constT t)]
  exact plus_swap _ _ _ _

theorem total_causal {F} (hf : Regular F) {n s t} (h : Same n s t) :
    Same n (total F s) (total F t) := h.add (hf.causal fun _ => h)

theorem iter_add {F} (hf : Regular F) (m) (s t : Series) :
    iterate (total F) m (s ⊞ t) = iterate (total F) m s ⊞ iterate (total F) m t := by
  induction m generalizing s t with
  | zero => rfl
  | succ m ih => simp only [iterate, total_add hf, ih]

theorem iter_causal {F} (hf : Regular F) (m) {n s t} (h : Same n s t) :
    Same n (iterate (total F) m s) (iterate (total F) m t) := by
  induction m generalizing s t with
  | zero => exact h
  | succ m ih => exact ih (total_causal hf h)

end History

end

/- Normalize.lean -/
section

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

end

/- Combinators.lean -/
section

namespace History
namespace Regular
variable {F G : Kernel}

theorem eval (i : Nat) : Regular (fun k => k i) where
  add _ _ := rfl
  causal h := h i
  suffix _ _ _ := rfl

theorem sum (hf : Regular F) (hg : Regular G) :
    Regular (fun k => F k ⊞ G k) where
  add k g := by rw [hf.add, hg.add, plus_swap]
  causal h := (hf.causal h).add (hg.causal h)
  suffix h w a := by simp only [plus, hf.suffix h, hg.suffix h]

theorem shift (hf : Regular F) : Regular (fun k => F (inc k)) where
  add k g := hf.add (inc k) (inc g)
  causal h := hf.causal (fun i => h (i+1))
  suffix h w a := hf.suffix (fun i => h (i+1)) w a

theorem comp {H : Nat → Kernel} (hf : Regular F) (hh : ∀ i, Regular (H i)) :
    Regular (fun k => F (fun i => H i k)) where
  add k g := by simp only [fun i => (hh i).add, hf.add]
  causal h := hf.causal fun i => (hh i).causal h
  suffix {k} h w a := by
    rw [hf.suffix (k := fun i => H i k) (fun i => (hh i).zero h)]
    have e : after (fun i => H i k) a = fun i => H i (after k a) :=
      funext fun i => funext fun v => (hh i).suffix h v a
    rw [e]

theorem prefixLetter (hf : Regular F) (x : Letter) :
    Regular (fun k => emit x (F k)) where
  add k g := by rw [hf.add, emit_plus]
  causal h := ((hf.causal h).step x).mono (Nat.le_succ _)
  suffix h w a := by
    cases w with
    | nil => simp [emit, hf.zero h]
    | cons b v => simp only [List.cons_append, emit, hf.suffix h]

theorem withTotal (hf : Regular F) (hg : Regular G) :
    Regular (fun k => total F (G k)) :=
  hg.sum (hf.comp (H := fun _ => G) fun _ => hg)

theorem withIter (hf : Regular F) (m : Nat) (hg : Regular G) :
    Regular (fun k => iterate (total F) m (G k)) := by
  induction m generalizing G with
  | zero => exact hg
  | succ m ih => exact ih (hf.withTotal hg)
end Regular

namespace Data.Laws
variable {d : Data} (l : d.Laws)
include l

theorem regR {G : Kernel} (hg : Regular G) : Regular (fun k => d.R (G k)) :=
  (hg.prefixLetter _).sum
    (l.regB.comp (H := fun j k => dn (d.pow j (G k)))
      fun j => (l.regB.withIter j hg).prefixLetter _)

theorem regZ : Regular d.Z :=
  l.regQ.comp (H := fun e k => up (d.H e (inc k))) fun e =>
    (l.regH e).shift.prefixLetter _

theorem regQrhs : Regular (fun k => k 0 ⊞ d.R (d.Q (inc k))) :=
  (Regular.eval 0).sum (l.regR l.regQ.shift)

theorem Zsplit (k : Test) :
    d.Z k = d.Q (fun e => match e with
       | 0 => up (k 1)
       | i+1 => up (d.H i (inc (incl d.r k)))) ⊞
      d.Z (fun j => dn (d.K (j-1) (inc k))) := by
  unfold Z
  rw [← l.regQ.add]
  apply congrArg d.Q
  funext e
  cases e with
  | zero =>
    rw [l.lastH0]
    exact emit_plus _ _ _
  | succ e =>
    rw [l.lastHS, fixed_inc]
    exact emit_plus _ _ _

theorem Ysplit (k : Test) :
    d.Y k = d.Q (fun e => match e with
       | 0 => up (k 0)
       | i+1 => up (d.J i (inc k))) ⊞
      d.Z (fun j => dn (d.D (j-1) (constT (k 0)))) := by
  unfold Y Z
  rw [← l.regQ.add]
  apply congrArg d.Q
  funext e
  cases e with
  | zero =>
    rw [l.lastJ0]
    exact emit_plus _ _ _
  | succ e =>
    rw [l.lastJS]
    exact emit_plus _ _ _
end Data.Laws
end History

end

/- Agreement.lean -/
section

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

end

/- Walk.lean -/
section

/- Paths in a finitely branching labelled graph. The continuation
may stop a path at any point, including its starting vertex. -/
namespace History
universe u v
abbrev Edges (S : Type u) := List (Letter × S)
abbrev Graph (S : Type u) := S → Edges S

variable {S : Type u} {T : Type v}

def acc (f : S → Nat) (a : Letter) : Edges S → Nat
  | [] => 0
  | (b,t) :: xs => (if b = a then f t else 0) + acc f a xs

theorem acc_append (f : S → Nat) (a) (x y : Edges S) :
    acc f a (x ++ y) = acc f a x + acc f a y := by
  induction x with
  | nil => simp [acc]
  | cons p x ih => cases p; simp [acc, ih, Nat.add_assoc]

theorem acc_add (f g : S → Nat) (a) (x : Edges S) :
    acc (fun s => f s + g s) a x = acc f a x + acc g a x := by
  induction x with
  | nil => rfl
  | cons p x ih =>
    obtain ⟨b,t⟩ := p
    by_cases h : b = a <;> simp [acc, h, ih] <;> omega

theorem acc_congr {f g : S → Nat} (a) {x : Edges S}
    (h : ∀ p ∈ x, f p.2 = g p.2) : acc f a x = acc g a x := by
  induction x with
  | nil => rfl
  | cons p x ih =>
    obtain ⟨b,t⟩ := p
    have eq := h (b,t) (by simp)
    have ih' := ih fun p hp => h p (by simp [hp])
    simp only [acc, ih', show f t = g t from eq]

def liftE (j : S → T) (x : Edges S) : Edges T := x.map fun p => (p.1, j p.2)

theorem acc_lift (j : S → T) (f : T → Nat) (a) (x : Edges S) :
    acc f a (liftE j x) = acc (fun t => f (j t)) a x := by
  induction x with
  | nil => rfl
  | cons p xs ih =>
    cases p
    simp only [liftE, List.map_cons, acc] at *
    rw [ih]

theorem acc_perm (f : S → Nat) (a) {x y : Edges S} (h : x.Perm y) :
    acc f a x = acc f a y := by
  induction h with
  | nil => rfl
  | cons p _ ih => cases p; simp only [acc, ih]
  | swap p q _ => cases p; cases q; simp only [acc]; omega
  | trans _ _ ih jh => exact ih.trans jh

def walk (E : Graph S) (k : S → Series) (s : S) : Series
  | [] => k s []
  | a :: w => k s (a :: w) + acc (fun t => walk E k t w) a (E s)

def one (e : Edges S) (k : S → Series) : Series
  | [] => 0
  | a :: w => acc (fun t => k t w) a e

theorem one_single (a) (s : S) (k : S → Series) :
    one [(a,s)] k = emit a (k s) := by
  funext w
  cases w <;> simp [one, acc, emit]

theorem walk_unfold (E : Graph S) (k : S → Series) (s : S) :
    walk E k s = k s ⊞ one (E s) (walk E k) := by
  funext w
  cases w <;> rfl

theorem walk_add (E : Graph S) (k g : S → Series) (s : S) :
    walk E (fun t => k t ⊞ g t) s = walk E k s ⊞ walk E g s := by
  funext w
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    simp only [walk, plus, ih, acc_add]
    omega

theorem walk_causal (E : Graph S) {k g : S → Series} {n : Nat}
    (h : ∀ i, Same n (k i) (g i)) (s : S) : Same n (walk E k s) (walk E g s) := by
  intro w hw
  induction w generalizing s with
  | nil => exact h s [] hw
  | cons a w ih =>
    have len : w.length < n := by simp at hw; omega
    simp only [walk, h s _ hw, fun t => ih t len]

theorem walk_zero (E : Graph S) (k : S → Series) (a) (s) :
    walk E k s [] = k s [] ∧ one (E s) k [] = 0 ∧ emit a (k s) [] = 0 := by
  exact ⟨rfl,rfl,rfl⟩

theorem walk_suffix (E : Graph S) {k : S → Series} (h : ∀ i, k i [] = 0)
    (s : S) (w : Word) (b : Letter) :
    walk E k s (w ++ [b]) = walk E (fun i v => k i (v ++ [b])) s w := by
  induction w generalizing s with
  | nil =>
    have z (x : Edges S) : acc (fun t => walk E k t []) b x = 0 := by
      induction x with
      | nil => rfl
      | cons p x ih =>
        cases p
        rw [acc, ih]
        simp [walk, h]
    change k s [b] + acc (fun t => walk E k t []) b (E s) = k s [b]
    rw [z, Nat.add_zero]
  | cons a w ih =>
    simp only [List.cons_append, walk, ih]

theorem walk_regular (E : Graph S) (s : S) (v : S → Nat) :
    Regular (fun k => walk E (fun t => k (v t)) s) where
  add k g := walk_add E (fun t => k (v t)) (fun t => g (v t)) s
  causal h := walk_causal E (fun t => h (v t)) s
  suffix h w a := walk_suffix E (fun t => h (v t)) s w a

/-- Split a path according to the last distinguished transition. -/
theorem walk_last (E F G : Graph S) (h : ∀ s, (E s).Perm (F s ++ G s))
    (k : S → Series) (s : S) :
    walk E k s = walk F k s ⊞ walk E (fun t => one (G t) (walk F k)) s := by
  funext w
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    let g : S → Series := fun t => one (G t) (walk F k)
    change k s (a::w) + acc (fun t => walk E k t w) a (E s) =
      k s (a::w) + acc (fun t => walk F k t w) a (F s) +
      (acc (fun t => walk F k t w) a (G s) + acc (fun t => walk E g t w) a (E s))
    have ih' (t : S) : walk E k t w = walk F k t w + walk E g t w := ih t
    simp only [ih', acc_add]
    rw [acc_perm (fun t => walk F k t w) a (h s), acc_append]
    omega


/-- Dually split at the first distinguished transition. -/
theorem walk_first (E F G : Graph S) (h : ∀ s, (E s).Perm (F s ++ G s))
    (k : S → Series) (s : S) :
    walk E k s = walk F k s ⊞ walk F (fun t => one (G t) (walk E k)) s := by
  funext w
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    let g : S → Series := fun t => one (G t) (walk E k)
    change k s (a::w) + acc (fun t => walk E k t w) a (E s) =
      k s (a::w) + acc (fun t => walk F k t w) a (F s) +
      (acc (fun t => walk E k t w) a (G s) + acc (fun t => walk F g t w) a (F s))
    rw [acc_perm _ a (h s), acc_append]
    have ih' : acc (fun t => walk E k t w) a (F s) =
        acc (fun t => walk F k t w + walk F g t w) a (F s) :=
      acc_congr _ fun p _ => ih p.2
    rw [ih', acc_add]
    omega

theorem walk_const (E : Graph S) (k : S → Series) (s : S) (e : E s = []) :
    walk E k s = k s := by
  funext w
  cases w <;> simp [walk, e, acc]

/-- Comparison at related vertices permits any enumeration of edges. -/
theorem walk_rel (E : Graph S) (F : Graph T) (k : S → Series) (g : T → Series)
    (P : S → T → Prop)
    (stop : ∀ x y, P x y → k x = g y)
    (step : ∀ x y, P x y → ∀ (a : Letter) (f : S → Nat) (h : T → Nat),
      (∀ i j, P i j → f i = h j) → acc f a (E x) = acc h a (F y))
    {x : S} {y : T} (h : P x y) : walk E k x = walk F g y := by
  funext w
  induction w generalizing x y with
  | nil => exact congrFun (stop _ _ h) _
  | cons a w ih =>
    simp only [walk, stop _ _ h]
    exact congrArg (fun z => g y (a::w) + z) (step x y h a _ _ (fun _ _ r => ih r))

theorem walk_embed (E : Graph S) (F : Graph T) (j : S → T)
    (h : ∀ x, F (j x) = liftE j (E x)) (g : T → Series) (x : S) :
    walk F g (j x) = walk E (fun s => g (j s)) x := by
  funext w
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [walk, walk, h, acc_lift]
    exact congrArg (fun z => g (j x) (a::w) + z) (acc_congr a fun p _ => ih p.2)

theorem walk_congr (E : Graph S) {k g : S → Series}
    {P : S → Prop} (h : ∀ t, P t → k t = g t)
    (hn : ∀ t, P t → ∀ p ∈ E t, P p.2)
    {s : S} (hs : P s) : walk E k s = walk E g s := by
  funext w
  induction w generalizing s with
  | nil => exact congrFun (h _ hs) []
  | cons a w ih =>
    simp only [walk, h _ hs]
    exact congrArg (fun z => g s (a::w) + z) (acc_congr _ fun p hp => ih (hn _ hs p hp))

end History

end

/- State.lean -/
section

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

end

/- Front.lean -/
section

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

end

/- Segments.lean -/
section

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

end

/- Order.lean -/
section

namespace History.Geo

abbrev Seq := List Nat
abbrev Cut := Seq × Seq

def Pair (a b : Nat) : Seq → Prop
  | [] => False
  | x :: w => (a = x ∧ b ∈ w) ∨ Pair a b w

def Triple (a b c : Nat) : Seq → Prop
  | [] => False
  | x :: w => (a = x ∧ Pair b c w) ∨ Triple a b c w

variable {a b c d e x y z m : Nat} {l r s t u v : Seq}

@[simp] theorem pair_nil : ¬ Pair a b [] := id
@[simp] theorem triple_nil : ¬ Triple a b c [] := id
@[simp] theorem pair_cons : Pair a b (x :: l) ↔ a = x ∧ b ∈ l ∨ Pair a b l := Iff.rfl
@[simp] theorem triple_cons : Triple a b c (x :: l) ↔ a = x ∧ Pair b c l ∨ Triple a b c l := Iff.rfl

theorem pair_append : Pair a b (l ++ r) ↔
    Pair a b l ∨ a ∈ l ∧ b ∈ r ∨ Pair a b r := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.cons_append, pair_cons, List.mem_append, List.mem_cons, ih]
    grind

theorem triple_append : Triple a b c (l ++ r) ↔
    Triple a b c l ∨ Pair a b l ∧ c ∈ r ∨ a ∈ l ∧ Pair b c r ∨ Triple a b c r := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.cons_append, triple_cons, pair_append, List.mem_cons, pair_cons, ih]
    grind

theorem Pair.left (p : Pair a b l) : a ∈ l := by
  induction l with
  | nil => cases p
  | cons x l ih =>
    rcases pair_cons.mp p with h|h
    · exact List.mem_cons.mpr (.inl h.1)
    · exact List.mem_cons.mpr (.inr (ih h))

theorem Pair.right (p : Pair a b l) : b ∈ l := by
  induction l with
  | nil => cases p
  | cons x l ih =>
    rcases pair_cons.mp p with h|h
    · exact List.mem_cons.mpr (.inr h.2)
    · exact List.mem_cons.mpr (.inr (ih h))

theorem Pair.pre (p : Pair a b l) (s : Seq) : Pair a b (s ++ l) :=
  pair_append.mpr (.inr (.inr p))
theorem Pair.post (p : Pair a b l) (s : Seq) : Pair a b (l ++ s) :=
  pair_append.mpr (.inl p)
theorem Pair.head (p : Pair a b l) (x : Nat) : Pair a b (x :: l) :=
  pair_cons.mpr (.inr p)
theorem Pair.cross (ha : a ∈ l) (hb : b ∈ r) : Pair a b (l ++ r) :=
  pair_append.mpr (.inr (.inl ⟨ha,hb⟩))

theorem Triple.fst (p : Triple a b c l) : Pair a b l := by
  induction l with
  | nil => cases p
  | cons x l ih =>
    rcases triple_cons.mp p with h|h
    · exact pair_cons.mpr (.inl ⟨h.1, h.2.left⟩)
    · exact (ih h).head _

theorem Triple.snd (p : Triple a b c l) : Pair b c l := by
  induction l with
  | nil => cases p
  | cons x l ih =>
    rcases triple_cons.mp p with h|h
    · exact h.2.head _
    · exact (ih h).head _

theorem Triple.post (p : Triple a b c l) (s : Seq) : Triple a b c (l ++ s) :=
  triple_append.mpr (.inl p)
theorem Triple.pair_mem (p : Pair a b l) (hc : c ∈ r) : Triple a b c (l ++ r) :=
  triple_append.mpr (.inr (.inl ⟨p,hc⟩))

theorem Pair.of_left (p : Pair a b (l ++ r)) (ha : a ∉ l) : Pair a b r := by
  rcases pair_append.mp p with h|h|h
  · exact False.elim (ha h.left)
  · exact False.elim (ha h.1)
  · exact h

theorem Pair.of_right (p : Pair a b (l ++ r)) (hb : b ∉ r) : Pair a b l := by
  rcases pair_append.mp p with h|h|h
  · exact h
  · exact False.elim (hb h.2)
  · exact False.elim (hb h.right)

theorem Triple.of_left (p : Triple a b c (l ++ r)) (ha : a ∉ l) :
    Triple a b c r := by
  rcases triple_append.mp p with h|h|h|h
  · exact False.elim (ha h.fst.left)
  · exact False.elim (ha h.1.left)
  · exact False.elim (ha h.1)
  · exact h

theorem Triple.of_right (p : Triple a b c (l ++ r)) (hc : c ∉ r) :
    Triple a b c l := by
  rcases triple_append.mp p with h|h|h|h
  · exact h
  · exact False.elim (hc h.2)
  · exact False.elim (hc h.2.right)
  · exact False.elim (hc h.snd.right)

theorem pair_filter {f : Nat → Bool} : Pair a b (l.filter f) ↔
    Pair a b l ∧ f a = true ∧ f b = true := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases h : f x <;> simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte,
      pair_cons, List.mem_filter, ih] <;> grind

def low (m : Nat) (w : Seq) : Seq := w.filter fun a => decide (a < m)

theorem mem_low : a ∈ low m l ↔ a ∈ l ∧ a < m := by simp [low]
theorem pair_low : Pair a b (low m l) ↔ Pair a b l ∧ a < m ∧ b < m := by
  simp [low, pair_filter]
theorem low_append (m : Nat) (l r : Seq) : low m (l ++ r) = low m l ++ low m r :=
  List.filter_append _ _
theorem low_of_small (h : ∀ a ∈ l, a < m) : low m l = l := by
  exact List.filter_eq_self.mpr fun a ha => decide_eq_true (h a ha)
theorem low_insert (l r : Seq) (h : m ≤ x) :
    low m (l ++ x :: r) = low m (l ++ r) := by
  simp [low, Nat.not_lt.mpr h]

def Inc (l : Seq) : Prop := ∀ ⦃a b⦄, Pair a b l → a < b
def Above (x : Nat) (l : Seq) : Prop := ∀ a ∈ l, x < a
def Below (x : Nat) (l : Seq) : Prop := ∀ a ∈ l, a < x
def Lower (l r : Seq) : Prop := ∀ a ∈ l, ∀ b ∈ r, a < b
def High (z : Nat) (l : Seq) : Prop := ∀ a ∈ l, z ≤ a

theorem Inc.cons (h : Inc l) (hx : Above x l) : Inc (x::l) := by
  intro a b p
  rcases pair_cons.mp p with ⟨rfl,hb⟩|h'
  · exact hx _ hb
  · exact h h'

theorem Inc.tail (h : Inc (x::l)) : Inc l := fun _ _ p => h (p.head _)
theorem Inc.sub (h : Inc (l ++ r)) : Inc l := fun _ _ p => h (p.post _)
theorem Inc.right (h : Inc (l ++ r)) : Inc r := fun _ _ p => h (p.pre _)
theorem Inc.fst (h : Inc (x::l)) : Above x l :=
  fun _ ha => h (pair_cons.mpr (.inl ⟨rfl,ha⟩))

theorem Above.left (h : Above x (l ++ r)) : Above x l :=
  fun _ ha => h _ (List.mem_append.mpr (.inl ha))
theorem Above.right (h : Above x (l ++ r)) : Above x r :=
  fun _ ha => h _ (List.mem_append.mpr (.inr ha))
theorem Below.left (h : Below x (l ++ r)) : Below x l :=
  fun _ ha => h _ (List.mem_append.mpr (.inl ha))
theorem Below.right (h : Below x (l ++ r)) : Below x r :=
  fun _ ha => h _ (List.mem_append.mpr (.inr ha))

theorem Above.append (hl : Above x l) (hr : Above x r) : Above x (l ++ r) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hl a) (hr a)
theorem Below.append (hl : Below x l) (hr : Below x r) : Below x (l ++ r) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hl a) (hr a)

theorem Above.ins (h : Above x (l++r)) (hx : x < a) : Above x (l ++ a::r) := by
  intro b hb
  simp only [List.mem_append, List.mem_cons] at hb
  rcases hb with hb|rfl|hb
  · exact h.left _ hb
  · exact hx
  · exact h.right _ hb

theorem Below.not_mem (h : Below x l) (ha : x ≤ a) : a ∉ l :=
  fun hm => Nat.not_lt.mpr ha (h _ hm)
theorem Above.not_mem (h : Above x l) (ha : a ≤ x) : a ∉ l :=
  fun hm => Nat.not_lt.mpr ha (h _ hm)

theorem Below.cons (h : Below x l) (ha : a < x) : Below x (a::l) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hm
  · exact ha
  · exact h b hm

theorem Below.tail (h : Below x (a::l)) : Below x l := fun _ hb => h _ (List.mem_cons.mpr (.inr hb))
theorem Below.hd (h : Below x (a::l)) : a < x := h _ (by simp)
theorem Below.mono (h : Below x l) (he : x ≤ y) : Below y l :=
  fun _ hb => Nat.lt_of_lt_of_le (h _ hb) he

theorem Lower.left (h : Lower (l ++ r) s) : Lower l s :=
  fun _ ha => h _ (List.mem_append.mpr (.inl ha))
theorem Lower.right (h : Lower (l ++ r) s) : Lower r s :=
  fun _ ha => h _ (List.mem_append.mpr (.inr ha))

end History.Geo

end

/- Gaps.lean -/
section

namespace History.Geo

def Ok2143 (l r : Seq) : Prop :=
  ∀ ⦃a b c⦄, Pair a b l → c ∈ r → b < a → a < c → False
def Ok246135 (l r : Seq) : Prop :=
  ∀ ⦃a b c d e⦄, Pair a b l → Triple c d e r → c < a → a < d → d < b → b < e → False
def Ok2413 (l r : Seq) : Prop :=
  ∀ ⦃a b c⦄, a ∈ l → Pair b c r → b < a → a < c → False
def Ok3142 (l r : Seq) : Prop :=
  ∀ ⦃a b c⦄, Pair a b l → c ∈ r → b < c → c < a → False

def Guard (z : Nat) (l : Seq) : Prop :=
  ∀ ⦃a b⦄, Pair a b l → z ≤ a → b < z → False

def Basic : Side → Seq → Seq → Prop
  | .A, l, r => Ok2143 l r ∧ Ok246135 l r
  | .B, l, r => Ok2413 l r

def Eligible (m : Side) (r : Bool) (z : Nat) (l s : Seq) : Prop :=
  Basic m l s ∧ (r = true → Ok3142 l s ∧ Guard z l)

def Strong (z : Nat) (l s : Seq) : Prop := High z l ∧ Lower s l

def Terminal (m : Side) (r : Bool) (z : Nat) (l s : Seq) : Prop :=
  if r then Strong z l s else Basic m l s

def Wins (z : Nat) (l r : Seq) : Prop :=
  (0 < z ∧ Below z l) ∨ ∃ x ∈ r, Below x l

noncomputable def direction (z : Nat) (l r : Seq) : Letter := by
  classical
  exact if Wins z l r then .down else .up

variable {m : Side} {r : Bool} {z x a b c y N : Nat} {l s t u v w : Seq}

theorem guard_zero : Guard 0 l := by
  intro a b _ _ hb
  omega

theorem High.guard (h : High z l) : Guard z l :=
  fun _ _ p _ hb => (Nat.not_lt.mpr (h _ p.right)) hb

theorem Strong.basic (h : Strong z l s) : Basic m l s := by
  cases m with
  | A =>
    constructor
    · intro a b c p hc _ hac
      have := h.2 _ hc _ p.left
      omega
    · intro a b c d e p q _ had _ _
      have := h.2 _ q.snd.left _ p.left
      omega
  | B =>
    intro a b c ha q _ hac
    have := h.2 _ q.right _ ha
    omega

theorem Strong.eligible (h : Strong z l s) : Eligible m r z l s := by
  refine ⟨h.basic, fun _ => ⟨?_, h.1.guard⟩⟩
  intro a b c p hc hbc _
  have := h.2 _ hc _ p.right
  omega

theorem front_ok (m r z s) : Eligible m r z [] s := by
  cases m <;> simp [Eligible, Basic, Ok2143, Ok246135, Ok2413, Ok3142, Guard]

theorem active_false : Eligible m false z l s ↔ Basic m l s := by
  simp [Eligible]

theorem lower_strong (hz : z ≤ x) (hs : Below x s)
    (h : Eligible m true z (x::l) s) (hd : ∀ a ∈ l, a ∉ s) :
    Strong z (x::l) s := by
  obtain ⟨ha,hg⟩ := h.2 rfl
  constructor
  · intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact hz
    · exact Nat.le_of_not_lt (hg (pair_cons.mpr (.inl ⟨rfl,hb⟩)) hz)
  · intro c hc b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact hs _ hc
    · have ne : b ≠ c := by intro e; subst c; exact hd b hb hc
      have e : ¬ b < c := fun hbc => ha (pair_cons.mpr (.inl ⟨rfl,hb⟩)) hc hbc (hs _ hc)
      omega

theorem lower_eligible (hz : z ≤ x) (hs : Below x s) (hd : ∀ a ∈ l, a ∉ s) :
    Eligible m r z (x::l) s ↔ Terminal m r z (x::l) s := by
  cases r with
  | false => exact active_false
  | true => exact ⟨fun h => lower_strong hz hs h hd, fun h => Strong.eligible h⟩

theorem front_added (hz : z ≤ x) (hl : Below x l) (hs : Below x s) :
    Terminal m r z (x::l) s ↔ Terminal m r z l s := by
  cases r with
  | true =>
    change Strong z (x::l) s ↔ Strong z l s
    simp [Strong, High, Lower, hz]
    intro _
    exact ⟨fun h a ha => (h a ha).2, fun h a ha => ⟨hs a ha, h a ha⟩⟩
  | false =>
    change Basic m (x::l) s ↔ Basic m l s
    cases m with
    | A =>
      constructor
      · exact fun h => ⟨fun _ _ _ p => h.1 (p.head x),
          fun _ _ _ _ _ p => h.2 (p.head x)⟩
      · intro h
        constructor
        · intro a b c p hc hba hac
          rcases pair_cons.mp p with ⟨rfl,_⟩|p
          · have := hs c hc; omega
          · exact h.1 p hc hba hac
        · intro a b c d e p q hca had hdb hbe
          rcases pair_cons.mp p with ⟨rfl,hb⟩|p
          · have := hl b hb; omega
          · exact h.2 p q hca had hdb hbe
    | B =>
      constructor
      · exact fun h _ _ _ ha => h (List.mem_cons.mpr (.inr ha))
      · intro h a b c ha q hba hac
        rcases List.mem_cons.mp ha with rfl|ha
        · have := hs c q.right; omega
        · exact h ha q hba hac

theorem Pair.insert (p : Pair a b (l ++ s)) (N : Nat) : Pair a b (l ++ N :: s) := by
  rcases pair_append.mp p with h|h|h
  · exact h.post _
  · exact Pair.cross h.1 (List.mem_cons.mpr (.inr h.2))
  · exact (h.head _).pre _

theorem Pair.erase (p : Pair a b (l ++ N :: s)) (ha : a ≠ N) (hb : b ≠ N) :
    Pair a b (l ++ s) := by
  rcases pair_append.mp p with h|h|h
  · exact h.post _
  · exact Pair.cross h.1 ((List.mem_cons.mp h.2).resolve_left hb)
  · exact ((pair_cons.mp h).resolve_left (fun e => ha e.1)).pre _

theorem terminal_ins (hz : z ≤ N) (hs : Below N s) :
    Terminal m r z (l ++ N :: t) s ↔ Terminal m r z (l ++ t) s := by
  cases r with
  | true =>
    change Strong z (l ++ N :: t) s ↔ Strong z (l ++ t) s
    simp only [Strong, High, Lower, List.mem_append, List.mem_cons]
    constructor
    · intro h
      exact ⟨fun _ ha => h.1 _ (ha.imp_right Or.inr), fun _ hc _ ha =>
        h.2 _ hc _ (ha.imp_right Or.inr)⟩
    · intro h
      constructor
      · intro b hb
        rcases hb with hb|rfl|hb
        · exact h.1 _ (.inl hb)
        · exact hz
        · exact h.1 _ (.inr hb)
      · intro c hc b hb
        rcases hb with hb|rfl|hb
        · exact h.2 _ hc _ (.inl hb)
        · exact hs _ hc
        · exact h.2 _ hc _ (.inr hb)
  | false =>
    change Basic m (l ++ N :: t) s ↔ Basic m (l ++ t) s
    cases m with
    | A =>
      constructor
      · exact fun h => ⟨fun _ _ _ p => h.1 (p.insert N),
          fun _ _ _ _ _ p => h.2 (p.insert N)⟩
      · intro h
        constructor
        · intro a b c p hc hba hac
          have := hs _ hc
          exact h.1 (p.erase (by omega) (by omega)) hc hba hac
        · intro a b c d e p q hca had hdb hbe
          have := hs _ q.snd.right
          exact h.2 (p.erase (by omega) (by omega)) q hca had hdb hbe
    | B =>
      constructor
      · intro h a b c ha
        apply h
        simp only [List.mem_append, List.mem_cons] at *
        exact ha.imp_right Or.inr
      · intro h a b c ha q hba hac
        have := hs _ q.right
        have ha' : a ∈ l ++ t := by
          simp only [List.mem_append, List.mem_cons] at ha ⊢
          exact ha.imp_right fun he => he.resolve_left (by omega)
        exact h ha' q hba hac

theorem dir_lower (hz : z ≤ x) (hs : Below x s) :
    direction z (x::l) s = .up := by
  have hn : ¬ Wins z (x::l) s := by
    rintro (⟨_,h⟩|⟨y,hy,h⟩)
    · have := h.hd; omega
    · have := h.hd; have := hs y hy; omega
  simp [direction, hn]

theorem dir_congr {Z : Nat} (h : Wins z l s ↔ Wins Z u v) :
    direction z l s = direction Z u v := by
  by_cases hw : Wins z l s
  · simp [direction, hw, h.mp hw]
  · simp [direction, hw, mt h.mpr hw]

end History.Geo

end

/- Run.lean -/
section

namespace History.Geo

def Pure (l r : Seq) : Prop :=
  Inc l ∧ ∀ ⦃a b c d⦄, Pair a b l → Pair c d r → c < a → a < d → d < b → False

def Maximal (l r : Seq) : Prop :=
  Pure l r ∧ ∀ u v, r = u ++ v → u ≠ [] → ¬ Pure (l ++ u) v

def Run (w : Seq) (k : Nat) : Prop :=
  ∃ l r, w = l ++ r ∧ l.length = k ∧ Maximal l r

/-- The low prefix ends just before the first entry at least z. -/
def Lead (z : Nat) (w : Seq) (k : Nat) : Prop :=
  ∃ l r, w = l ++ r ∧ l.length = k ∧ Below z l ∧
    (r = [] ∨ ∃ b s, r = b :: s ∧ z ≤ b)

/-- In a marked frame the anchors seen below M remember a maximal
prefix of the word just before the latest lower insertion. -/
structure Fence (x M : Nat) (u w : Seq) : Prop where
  xm : x < M
  upper : Above x u
  distinct : M ∉ u
  lower : Below M w
  witness : ∃ c ∈ w, c < x
  stop : Maximal (x :: low M u) w
  unique : ((x :: low M u) ++ w).Nodup

variable {a b c d x M z k : Nat} {l r s t u v w p : Seq}

theorem Pure.shrink (h : Pure (l ++ s) r) : Pure l (s ++ r) := by
  refine ⟨h.1.sub, ?_⟩
  intro a b c d pab pcd hca had hdb
  have nc : c ∉ s := fun hc =>
    Nat.lt_asymm hca (h.1 (Pair.cross pab.left hc))
  exact h.2 (pab.post _) (pcd.of_left nc) hca had hdb

theorem Pure.fewer_right (h : Pure l (r ++ s)) : Pure l r :=
  ⟨h.1, fun _ _ _ _ pab pcd => h.2 pab (pcd.post _)⟩

theorem Maximal.ext (h : Maximal l r) (eq : r = a :: t) : ¬ Pure (l ++ [a]) t :=
  h.2 [a] t eq (by simp)

theorem maximal_cons (h : Pure l (a :: t)) (hn : ¬ Pure (l ++ [a]) t) :
    Maximal l (a :: t) := by
  refine ⟨h, ?_⟩
  intro u v eq ne hu
  obtain ⟨b,w,rfl⟩ := List.exists_cons_of_ne_nil ne
  simp only [List.cons_append, List.cons.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  apply hn
  apply Pure.shrink
  simpa using hu

theorem maximal_nil (h : Pure l []) : Maximal l [] := by
  refine ⟨h, ?_⟩
  intro u v eq ne
  simp at eq
  exact False.elim (ne eq.1)

theorem run_empty : Run [] 0 := by
  exact ⟨[],[],rfl,rfl,maximal_nil (by simp [Pure, Inc])⟩

theorem lead_empty (z) : Lead z [] 0 :=
  ⟨[],[],rfl,rfl,by simp [Below],.inl rfl⟩

theorem lead_head (hx : z ≤ x) : Lead z (x::w) 0 :=
  ⟨[],x::w,rfl,rfl,by simp [Below],.inr ⟨x,w,rfl,hx⟩⟩

theorem Lead.pad (h : Lead z w k) (hx : x < z) : Lead z (x::w) (k+1) := by
  obtain ⟨l,r,rfl,hl,hb,ht⟩ := h
  exact ⟨x::l,r,rfl,by simp [hl],hb.cons hx,ht⟩

theorem Pure.cons (h : Pure l r) (hl : Above x l) (hr : Above x r) : Pure (x::l) r := by
  refine ⟨h.1.cons hl, ?_⟩
  intro a b c d pab pcd hca had hdb
  rcases pair_cons.mp pab with ⟨rfl,_⟩|p
  · have := hr _ pcd.left
    omega
  · exact h.2 p pcd hca had hdb

theorem Pure.tail (h : Pure (x::l) r) : Pure l r :=
  ⟨h.1.tail, fun _ _ _ _ pab => h.2 (pab.head x)⟩

theorem Run.pad (h : Run w k) (hx : Above x w) : Run (x::w) (k+1) := by
  obtain ⟨l,r,rfl,hl,hm⟩ := h
  refine ⟨x::l,r,rfl,by simp [hl],hm.1.cons hx.left hx.right,?_⟩
  intro u v e ne hu
  exact hm.2 u v e ne hu.tail

theorem Run.init (h : Run u k) (hu : Above x u) (hp : Below x p) :
    Run (x :: u ++ p) (k+1) := by
  obtain ⟨l,r,rfl,hl,hm⟩ := h
  have htop := hm.1.cons hu.left hu.right
  have pure : Pure (x::l) (r ++ p) := by
    refine ⟨htop.1, ?_⟩
    intro a b c d pab pcd hca had hdb
    have hax : x ≤ a := by
      rcases List.mem_cons.mp pab.left with rfl|ha
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (hu.left _ ha)
    exact htop.2 pab (pcd.of_right (hp.not_mem (by omega))) hca had hdb
  refine ⟨x::l,r++p,by simp,by simp [hl],pure,?_⟩
  intro s t eq ne hs
  rcases List.append_eq_append_iff.mp eq with ⟨w,rfl,_⟩|⟨w,_,rfl⟩
  · cases w with
    | nil =>
      simp only [List.append_nil] at ne hs
      have et : t = p := by simpa using eq.symm
      subst t
      exact hm.2 r [] (by simp) ne (by
        have h' : Pure (l ++ r) ([] ++ p) := hs.tail
        exact h'.fewer_right)
    | cons y ys =>
      have ty : y ∈ p := by
        have ep := List.append_cancel_left (show r ++ p = r ++ (y::ys ++ t) by simpa using eq)
        simp [ep]
      have := hp y ty
      have := hs.1.fst y (by simp)
      omega
  · exact hm.2 s w (by
      have er := List.append_cancel_right (show r ++ p = (s++w) ++ p by simpa using eq)
      exact er) ne hs.tail.fewer_right

theorem Fence.ins (f : Fence x M (l ++ r) w) (hn : M < a) :
    Fence x M (l ++ a::r) w := by
  refine ⟨f.xm, f.upper.ins (Nat.lt_trans f.xm hn), ?_, f.lower, f.witness, ?_, ?_⟩
  · have := f.distinct
    simp only [List.mem_append, List.mem_cons] at *
    grind
  · rw [low_insert _ _ (Nat.le_of_lt hn)]
    exact f.stop
  · rw [low_insert _ _ (Nat.le_of_lt hn)]
    exact f.unique

theorem Fence.anchors (f : Fence x M u w) : Inc (x :: low M u) := f.stop.1.1

theorem Fence.back (f : Fence x M u w) (hv : Below x v) :
    ∀ a ∈ w ++ M::v, a ≤ M := by
  intro a ha
  simp only [List.mem_append, List.mem_cons] at ha
  rcases ha with ha|rfl|ha
  · exact Nat.le_of_lt (f.lower _ ha)
  · exact Nat.le_refl _
  · exact Nat.le_trans (Nat.le_of_lt (hv _ ha)) (Nat.le_of_lt f.xm)


theorem Fence.no_pair (f : Fence x M (l ++ r) w) (hv : Below x v)
    (pab : Pair a b (x::l)) (hb : b < M)
    (pcd : Pair c d (r ++ (w ++ M::v))) (hca : c < a) (had : a < d) (hdb : d < b) :
    False := by
  have hax : x ≤ a := by
    rcases List.mem_cons.mp pab.left with rfl|ha
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (f.upper.left _ ha)
  have hlow : Pair a b (x::low M l) := by
    rcases pair_cons.mp pab with ⟨rfl,hm⟩|h
    · exact pair_cons.mpr (.inl ⟨rfl,mem_low.mpr ⟨hm,hb⟩⟩)
    · exact (pair_low.mpr ⟨h,by omega,hb⟩).head _
  have hstop := f.stop.1
  rw [low_append, ← List.cons_append] at hstop
  have hc : c ∉ r := by
    intro h
    have := hstop.1 (Pair.cross hlow.left (mem_low.mpr ⟨h,by omega⟩))
    omega
  have hd : d ∉ M::v := by
    intro h
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := hv _ h
      omega
  exact hstop.2 (hlow.post _) ((pcd.of_left hc).of_right hd) hca had hdb

theorem Fence.run (f : Fence x M u w) (hv : Below x v) (lead : Lead M u k) :
    Run (x :: u ++ (w ++ M::v)) (k+1) := by
  obtain ⟨l,r,rfl,hl,hlo,hr⟩ := lead
  have pure : Pure (x::l) (r ++ (w ++ M::v)) := by
    have h := f.anchors
    rw [low_append, low_of_small hlo, ← List.cons_append] at h
    refine ⟨h.sub, ?_⟩
    intro a b c d pab pcd hca had hdb
    exact f.no_pair hv pab ((hlo.cons f.xm) b pab.right) pcd hca had hdb
  refine ⟨x::l,r ++ (w ++ M::v),by simp,by simp [hl],?_⟩
  rcases hr with rfl|⟨b,t,rfl,hb⟩
  · simp only [List.nil_append] at pure ⊢
    have hp := f.stop
    rw [List.append_nil, low_of_small hlo] at hp
    obtain ⟨c,hc,hcx⟩ := f.witness
    cases w with
    | nil => cases hc
    | cons a w =>
      apply maximal_cons pure
      intro h'
      exact hp.ext rfl h'.fewer_right
  · apply maximal_cons pure
    intro he
    have ne : M ≠ b := fun e => f.distinct (by simp [e])
    obtain ⟨c,hc,hcx⟩ := f.witness
    have ab : Pair x b ((x::l) ++ [b]) := Pair.cross (by simp) (by simp)
    have cd : Pair c M (t ++ (w ++ M::v)) := (Pair.cross hc (by simp)).pre _
    exact he.2 ab cd hcx f.xm (by omega)

theorem Pair.ne (p : Pair a b l) (hd : l.Nodup) : a ≠ b := by
  induction l with
  | nil => cases p
  | cons x l ih =>
    have h := List.nodup_cons.mp hd
    rcases pair_cons.mp p with ⟨rfl,hb⟩|h'
    · exact fun e => h.1 (e.symm ▸ hb)
    · exact ih h' h.2

/-- A violation of purity blocks every later insertion tested
against a larger entry on the right. -/
theorem impure_dead (hd : l.Nodup) (h : ¬ Pure l r) (hl : Below M l)
    (he : Basic .A l (r ++ M::v)) : False := by
  apply h
  constructor
  · intro a b p
    have e := he.1 p (show M ∈ r ++ M::v by simp)
    have hn : ¬ b < a := fun hw => e hw (hl a p.left)
    exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt hn) (p.ne hd)
  · intro a b c d pab pcd hca had hdb
    exact he.2 pab (Triple.pair_mem pcd (by simp)) hca had hdb (hl _ pab.right)


theorem Fence.dead (f : Fence x M u (l ++ r)) (hne : l ≠ []) :
    ¬ Basic .A ((x::u) ++ l) (r ++ M::v) := by
  intro he
  have hd : (((x :: low M u) ++ l) ++ r).Nodup := by simpa using f.unique
  have high : Below M ((x::low M u) ++ l) :=
    ((show Below M (low M u) from fun _ h => (mem_low.mp h).2).cons f.xm).append f.lower.left
  have lift : ∀ ⦃a b⦄, Pair a b ((x :: low M u) ++ l) → Pair a b ((x::u) ++ l) := by
    intro a b p
    have eq : low M ((x::u) ++ l) = (x :: low M u) ++ l := by
      rw [low_append, low_of_small f.lower.left]
      simp [low, f.xm]
    rw [← eq] at p
    exact (pair_low.mp p).1
  exact impure_dead (v := v) (List.nodup_append.mp hd).1 (f.stop.2 _ _ rfl hne)
    high ⟨fun _ _ _ p => he.1 (lift p), fun _ _ _ _ _ p => he.2 (lift p)⟩

theorem Run.fence (hr : Run (x::s) (k+1)) (hlo : ∃ c ∈ s, c < x)
    (hm : Below M (x::s)) (hd : (x::s).Nodup) :
    ∃ l w, s = l ++ w ∧ l.length = k ∧ Inc l ∧ Below M l ∧ Fence x M l w := by
  obtain ⟨t,w,eq,ht,hmax⟩ := hr
  cases t with
  | nil => simp at ht
  | cons a l =>
    simp only [List.cons_append, List.cons.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    have h := hmax.1.1
    refine ⟨l,w,rfl,by simpa using ht,h.tail,hm.tail.left,
      hm.hd,h.fst,hm.tail.left.not_mem (Nat.le_refl _),hm.tail.right,?_,?_,?_⟩
    · obtain ⟨c,hc,hcx⟩ := hlo
      exact ⟨c,(List.mem_append.mp hc).resolve_left (h.fst.not_mem (by omega)),hcx⟩
    · rw [low_of_small hm.tail.left]
      exact hmax
    · rw [low_of_small hm.tail.left]
      exact hd

end History.Geo

end

/- Interior.lean -/
section

namespace History.Geo

variable {r : Bool} {z x M a b : Nat} {l s u v w p : Seq}

/-- The selected local gaps lift along an interval of the ambient word. -/
structure Interior (m : Side) (r : Bool) (z Z : Nat) (p u v : Seq) : Prop where
  ok : ∀ l s, u = l ++ s →
    (Eligible m r z (p ++ l) (s ++ v) ↔ Eligible m r Z l s)
  dir : ∀ l s, u = l ++ s →
    direction z (p ++ l) (s ++ v) = direction Z l s

theorem pad_ok (ha : a < z) (h : Above a (l ++ s)) :
    Eligible .A r z (a::l) s ↔ Eligible .A r z l s := by
  constructor
  · intro he
    refine ⟨⟨fun _ _ _ p => he.1.1 (p.head _), fun _ _ _ _ _ p => he.1.2 (p.head _)⟩,?_⟩
    intro hr
    exact ⟨fun _ _ _ p => (he.2 hr).1 (p.head _),fun _ _ p => (he.2 hr).2 (p.head _)⟩
  · intro he
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro x y c p hc hyx hxc
      rcases pair_cons.mp p with ⟨rfl,hy⟩|p
      · have := h.left _ hy; omega
      · exact he.1.1 p hc hyx hxc
    · intro x y c d e p q hcx hxd hdy hye
      rcases pair_cons.mp p with ⟨rfl,_⟩|p
      · have := h.right _ q.fst.left; omega
      · exact he.1.2 p q hcx hxd hdy hye
    · intro hr
      constructor
      · intro x y c p hc hyc hcx
        rcases pair_cons.mp p with ⟨rfl,_⟩|p
        · have := h.right _ hc; omega
        · exact (he.2 hr).1 p hc hyc hcx
      · intro x y p hx hy
        rcases pair_cons.mp p with ⟨rfl,_⟩|p
        · omega
        · exact (he.2 hr).2 p hx hy

theorem pad_int (r : Bool) (ha : a < z) (h : Above a u) : Interior .A r z z [a] u [] where
  ok l s eq := by
    subst u
    simpa using (pad_ok (r := r) ha h)
  dir l s eq := by
    subst u
    simp only [List.append_nil, List.cons_append, List.nil_append]
    apply dir_congr
    constructor
    · rintro (⟨hz,hb⟩|⟨x,hx,hb⟩)
      · exact .inl ⟨hz,hb.tail⟩
      · exact .inr ⟨x,hx,hb.tail⟩
    · rintro (⟨hz,hb⟩|⟨x,hx,hb⟩)
      · exact .inl ⟨hz,hb.cons ha⟩
      · exact .inr ⟨x,hx,hb.cons (h.right _ hx)⟩

theorem plain_dir (hz : z ≤ x) (hu : Lower (x::p) (l ++ s)) (hv : Below x v) :
    direction z ((x::p) ++ l) (s ++ v) = direction 0 l s := by
  apply dir_congr
  constructor
  · rintro (⟨_,hb⟩|⟨y,hy,hb⟩)
    · have := hb.left.hd; omega
    · rcases List.mem_append.mp hy with hy|hy
      · exact .inr ⟨_,hy,hb.right⟩
      · have := hb.left.hd
        have := hv y hy
        omega
  · rintro (⟨hh,_⟩|⟨y,hy,hb⟩)
    · omega
    · have he : Below y (x::p) := fun a ha => hu _ ha _ (List.mem_append.mpr (.inr hy))
      exact .inr ⟨_,List.mem_append.mpr (.inl hy),he.append hb⟩

theorem init_ok (hz : z ≤ x) (hu : Above x (l ++ s)) (hv : Below x v) :
    Eligible .A r z (x::l) (s ++ v) ↔ Eligible .A r 0 l s := by
  constructor
  · intro he
    refine ⟨⟨?_,?_⟩,?_⟩
    · exact fun _ _ _ p hc => he.1.1 (p.head _) (List.mem_append.mpr (.inl hc))
    · exact fun _ _ _ _ _ p q => he.1.2 (p.head _) (q.post _)
    · intro hr
      exact ⟨fun _ _ _ p hc => (he.2 hr).1 (p.head _) (List.mem_append.mpr (.inl hc)),
        guard_zero⟩
  · intro he
    have top : High x (x::l) := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (hu.left _ hy)
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro a b c p hc hba hac
      have := top _ p.right
      have hcs := (List.mem_append.mp hc).resolve_right (hv.not_mem (by omega))
      rcases pair_cons.mp p with ⟨rfl,_⟩|p
      · omega
      · exact he.1.1 p hcs hba hac
    · intro a b c d e p q hca had hdb hbe
      have := top _ p.right
      have hq := q.of_right (hv.not_mem (by omega))
      rcases pair_cons.mp p with ⟨rfl,_⟩|p
      · have := hu.right _ hq.fst.left
        omega
      · exact he.1.2 p hq hca had hdb hbe
    · intro hr
      refine ⟨?_, High.guard (fun a ha => Nat.le_trans hz (top a ha))⟩
      intro a b c p hc hbc hca
      have := top _ p.right
      have hcs := (List.mem_append.mp hc).resolve_right (hv.not_mem (by omega))
      rcases pair_cons.mp p with ⟨rfl,_⟩|p
      · omega
      · exact (he.2 hr).1 p hcs hbc hca

theorem init_int (r : Bool) (hz : z ≤ x) (hu : Above x u) (hv : Below x v) :
    Interior .A r z 0 [x] u v where
  ok l s eq := by subst u; exact init_ok hz hu hv
  dir l s eq := by
    subst u
    exact plain_dir hz (by simpa [Lower, Above] using hu) hv

theorem Fence.dir (f : Fence x M (l ++ s) w) (hz : z ≤ x) (hv : Below x v) :
    direction z (x::l) (s ++ (w ++ M::v)) = direction M l s := by
  apply dir_congr
  constructor
  · rintro (⟨_,hb⟩|⟨y,hy,hb⟩)
    · have := hb.hd; omega
    · rcases List.mem_append.mp hy with hy|hy
      · exact .inr ⟨_,hy,hb.tail⟩
      · exact .inl ⟨Nat.zero_lt_of_lt f.xm,hb.tail.mono (f.back hv y hy)⟩
  · rintro (⟨_,hb⟩|⟨y,hy,hb⟩)
    · exact .inr ⟨M,by simp,hb.cons f.xm⟩
    · exact .inr ⟨_,List.mem_append.mpr (.inl hy),hb.cons (f.upper.right _ hy)⟩

theorem Fence.inv (f : Fence x M (l ++ s) w) (pab : Pair a b (x::l)) (hba : b < a) :
    Pair a b l ∧ M < a := by
  rcases pair_cons.mp pab with ⟨rfl,hb⟩|p
  · have := f.upper.left _ hb
    omega
  refine ⟨p,?_⟩
  have ne : a ≠ M := fun e => f.distinct (e ▸ List.mem_append.mpr (.inl p.left))
  by_cases ha : a < M
  · have := f.anchors.tail (pair_low.mpr ⟨p.post _,ha,by omega⟩)
    omega
  · omega

theorem Fence.ok (f : Fence x M (l ++ s) w) (hz : z ≤ x) (hv : Below x v) :
    Eligible .A r z (x::l) (s ++ (w ++ M::v)) ↔ Eligible .A r M l s := by
  constructor
  · intro he
    refine ⟨⟨?_,?_⟩,?_⟩
    · exact fun _ _ _ p hc => he.1.1 (p.head _) (List.mem_append.mpr (.inl hc))
    · exact fun _ _ _ _ _ p q => he.1.2 (p.head _) (q.post _)
    · intro hr
      refine ⟨fun _ _ _ p hc => (he.2 hr).1 (p.head _) (List.mem_append.mpr (.inl hc)), ?_⟩
      intro a b p ha hb
      have ne : a ≠ M := fun e => f.distinct (e ▸ List.mem_append.mpr (.inl p.left))
      exact (he.2 hr).1 (p.head _) (show M ∈ s ++ (w ++ M::v) by simp) hb (by omega)
  · intro he
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro a b c p hc hba hac
      obtain ⟨pp,ha⟩ := f.inv p hba
      rcases List.mem_append.mp hc with hc|hc
      · exact he.1.1 pp hc hba hac
      · have := f.back hv _ hc
        omega
    · intro a b c d e p q hca had hdb hbe
      by_cases hb : b < M
      · exact f.no_pair hv p hb q.fst hca had hdb
      have ne : e ∉ w ++ M::v := fun hel => by have := f.back hv _ hel; omega
      have hs := q.of_right ne
      rcases pair_cons.mp p with ⟨rfl,_⟩|p
      · have := f.upper.right _ hs.fst.left
        omega
      · exact he.1.2 p hs hca had hdb hbe
    · intro hr
      have hi : High z (x::l) := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact hz
        · exact Nat.le_trans hz (Nat.le_of_lt (f.upper.left _ ha))
      refine ⟨?_, hi.guard⟩
      intro a b c p hc hbc hca
      obtain ⟨pp,ha⟩ := f.inv p (by omega)
      rcases List.mem_append.mp hc with hc|hc
      · exact (he.2 hr).1 pp hc hbc hca
      · have := f.back hv _ hc
        exact (he.2 hr).2 pp (by omega) (by omega)

theorem Fence.interior (f : Fence x M u w) (r : Bool) (hz : z ≤ x) (hv : Below x v) :
    Interior .A r z M [x] u (w ++ M::v) where
  ok l s eq := by subst u; exact f.ok hz hv
  dir l s eq := by subst u; exact f.dir hz hv

end History.Geo

end

/- Plain.lean -/
section

namespace History.Geo

/-- The current plain block lies above a formerly eligible gap.
If that gap was past the first entry, the old prefix ends below x. -/
structure Block (r : Bool) (x : Nat) (p u v : Seq) : Prop where
  above : Lower (x::p) u
  below : Below x v
  legal : Ok2413 (x::p) v
  strong : r = true → Lower v (x::p)
  kills : ∀ c d, p = c ++ d → d ≠ [] → (∃ a ∈ d, a < x) ∧ u ≠ []

variable {r : Bool} {x a b c N : Nat} {l s t u v w p : Seq}

theorem Block.hi (h : Block r x p u v) : Above x u := h.above _ (by simp)
theorem Block.lo (h : Block r x p u v) (ha : a ∈ u) : Below a (x::p) :=
  fun _ hb => h.above _ hb _ ha

theorem Block.ins (h : Block r x p (l ++ s) v) (hn : Below N (x::p)) :
    Block r x p (l ++ N::s) v := by
  refine ⟨?_,h.below,h.legal,h.strong,?_⟩
  · intro a ha
    exact (show Above a (l ++ s) from h.above _ ha).ins (hn _ ha)
  · intro c d e ne
    exact ⟨(h.kills c d e ne).1,by simp⟩

theorem Block.dead (h : Block r x (l ++ s) u v) (hne : s ≠ []) :
    ¬ Eligible .B r 0 (x::l) (s ++ (u ++ v)) := by
  intro he
  obtain ⟨⟨b,hb,hbx⟩,hu⟩ := h.kills l s rfl hne
  obtain ⟨c,u,rfl⟩ := List.exists_cons_of_ne_nil hu
  exact he.1 (show x ∈ x::l by simp) (Pair.cross hb (show c ∈ c::u ++ v by simp))
    hbx (h.hi _ (by simp))

theorem Block.ok (h : Block r x p (l ++ s) v) :
    Eligible .B r 0 ((x::p) ++ l) (s ++ v) ↔ Eligible .B r 0 l s := by
  constructor
  · intro he
    refine ⟨?_,?_⟩
    · exact fun _ _ _ ha q => he.1 (List.mem_append.mpr (.inr ha)) (q.post _)
    · exact fun hr => ⟨fun _ _ _ p hc => (he.2 hr).1 (p.pre _)
        (List.mem_append.mpr (.inl hc)),guard_zero⟩
  · intro he
    refine ⟨?_,?_⟩
    · intro a b c ha q hba hac
      rcases List.mem_append.mp ha with ha|ha
      · have nb : b ∉ s := fun hb => Nat.lt_asymm hba
          (h.above _ ha _ (List.mem_append.mpr (.inr hb)))
        exact h.legal ha (q.of_left nb) hba hac
      · have := h.hi.left _ ha
        exact he.1 ha (q.of_right (h.below.not_mem (by omega))) hba hac
    · intro hr
      refine ⟨?_,guard_zero⟩
      intro a b c q hc hbc hca
      rcases pair_append.mp q with hp|hp|hp
      · rcases List.mem_append.mp hc with hc|hc
        · have := h.above _ hp.left _ (List.mem_append.mpr (.inr hc))
          omega
        · have := h.strong hr _ hc _ hp.right
          omega
      · have := h.above _ hp.1 _ (List.mem_append.mpr (.inl hp.2))
        omega
      · have := h.hi.left _ hp.right
        exact (he.2 hr).1 hp ((List.mem_append.mp hc).resolve_right
          (h.below.not_mem (by omega))) hbc hca

theorem Block.interior (h : Block r x p u v) : Interior .B r 0 0 (x::p) u v where
  ok l s eq := by subst u; exact h.ok
  dir l s eq := by subst u; exact plain_dir (Nat.zero_le _) h.above h.below

theorem low_end (hs : Below x s) (hne : s ≠ []) (eq : l ++ s = t ++ u)
    (nu : u ≠ []) : ∃ a ∈ u, a < x := by
  rcases List.append_eq_append_iff.mp eq with ⟨v,_,rfl⟩|⟨v,_,rfl⟩
  · obtain ⟨a,w,rfl⟩ := List.exists_cons_of_ne_nil nu
    exact ⟨a,by simp,hs.right.hd⟩
  · obtain ⟨a,w,rfl⟩ := List.exists_cons_of_ne_nil hne
    exact ⟨a,by simp,hs.hd⟩

theorem Block.next (hne : s ≠ []) (hl : Below x s) (hv : Below x v)
    (hN : Below N (x::l++s)) (he : Terminal .B r 0 (x::l++s) v) :
    Block r x (l++s) [N] v := by
  refine ⟨?_,hv,?_,?_,?_⟩
  · intro a ha b hb
    have e := List.mem_singleton.mp hb
    subst b
    exact hN _ ha
  · cases r with
    | false => exact he
    | true => exact Strong.basic (m := .B) he
  · intro hr
    subst r
    exact (show Strong 0 (x::l++s) v from he).2
  · intro c d e ne
    exact ⟨low_end hl hne e ne,by simp⟩

theorem block_reset (r : Bool) (hv : Below x v) : Block r x [] [] v := by
  refine ⟨by simp [Lower],hv,?_,?_,?_⟩
  · intro a b c ha p _ hac
    have := List.mem_singleton.mp ha
    have := hv _ p.right
    omega
  · intro _ a ha b hb
    have := List.mem_singleton.mp hb
    subst b
    exact hv _ ha
  · intro c d e ne
    simp at e
    exact False.elim (ne e.2)

/-- In a plain or initial frame precisely the end gap of the inner
interval gives a component boundary. -/
theorem plain_strong {z : Nat} (hp : High z (x::p)) (hu : Lower (x::p) (l ++ s))
    (hv : Lower v (x::p)) :
    Strong z ((x::p) ++ l) (s ++ v) ↔ s = [] := by
  constructor
  · intro h
    cases s with
    | nil => rfl
    | cons a s =>
      have := h.2 a (by simp) x (by simp)
      have := hu x (by simp) a (by simp)
      omega
  · rintro rfl
    simp only [List.nil_append, List.append_nil] at *
    constructor
    · intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact hp _ ha
      · exact Nat.le_trans (hp x (by simp)) (Nat.le_of_lt (hu x (by simp) _ ha))
    · intro a ha b hb
      rcases List.mem_append.mp hb with hb|hb
      · exact hv _ ha _ hb
      · exact Nat.lt_trans (hv _ ha x (by simp)) (hu x (by simp) _ hb)

end History.Geo

end

/- Cuts.lean -/
section

namespace History.Geo

def link (p s : Seq) (q : Cut) : Cut := (p ++ q.1, q.2 ++ s)

def gaps : Seq → List Cut
  | [] => [([], [])]
  | a::w => ([], a::w) :: (gaps w).map (link [a] [])

def inner (p u s : Seq) : List Cut := (gaps u).map (link p s)
def posGaps (w : Seq) : List Cut := (gaps w).tail
def later (p s : Seq) : List Cut := (posGaps s).map (link p [])
def before (p s : Seq) : List Cut := (gaps p).dropLast.map (link [] s)

variable {l r p u v s t w : Seq} {x N : Nat}

theorem gaps_start (w : Seq) : gaps w = ([],w) :: posGaps w := by cases w <;> rfl

@[simp] theorem pos_nil : posGaps [] = [] := rfl
@[simp] theorem pos_cons (a w) : posGaps (a::w) = inner [a] w [] := rfl

theorem link_comp (p s t v) : link p s ∘ link t v = link (p++t) (v++s) := by
  funext q
  simp [link]

theorem inner_nil (p s) : inner p [] s = [(p,s)] := by simp [inner, gaps, link]
theorem inner_cons (p a u s) :
    inner p (a::u) s = (p,(a::u)++s) :: inner (p++[a]) u s := by
  simp only [inner, gaps, List.map_cons, List.map_map, link_comp]
  simp [link]

theorem link_id : link [] [] = id := by funext q; simp [link]

theorem inner_self (w) : inner [] w [] = gaps w := by simp [inner,link_id]

theorem later_zero (s) : later [] s = posGaps s := by simp [later, link_id]

theorem later_cons (p a u) : later p (a::u) = inner (p++[a]) u [] := by
  simp [later, pos_cons, inner, link_comp]

theorem inner_later (p s) : inner p s [] = (p,s) :: later p s := by
  unfold inner later
  rw [gaps_start, List.map_cons]
  simp [link]

theorem inner_append (p u v s) :
    inner p (u++v) s =
      inner p u (v++s) ++ (posGaps v).map (link (p++u) s) := by
  induction u generalizing p with
  | nil =>
    simp only [List.nil_append, inner_nil, List.append_nil, List.singleton_append]
    unfold inner
    rw [gaps_start, List.map_cons]
    simp [link]
  | cons a u ih =>
    rw [List.cons_append, inner_cons, inner_cons, ih]
    simp [List.append_assoc]

theorem pos_append (u v) :
    posGaps (u++v) = (posGaps u).map (link [] v) ++ later u v := by
  cases u with
  | nil => simp [later_zero]
  | cons a u =>
    simp only [List.cons_append, pos_cons, inner_append, List.append_nil, later]
    simp [inner, link_comp]

theorem before_nil (s) : before [] s = [] := rfl
theorem before_cons (a p s) : before (a::p) s =
    ([],(a::p)++s) :: (before p s).map (link [a] []) := by
  have hn : (gaps p).map (link [a] []) ≠ [] := by rw [gaps_start]; simp
  unfold before
  rw [gaps, List.dropLast_cons_of_ne_nil hn, List.map_cons, ← List.map_dropLast,
    List.map_map, List.map_map, link_comp, link_comp]
  simp [link]

theorem gaps_join (p s) : gaps (p ++ s) = before p s ++ inner p s [] := by
  induction p with
  | nil => simp [before_nil, inner_self]
  | cons a p ih =>
    rw [List.cons_append, gaps, ih, List.map_append, before_cons]
    simp [inner,link_comp]

theorem pos_init (x u v) : posGaps (x::u ++ v) =
    inner [x] u v ++ later (x::u) v := by
  simp only [List.cons_append, pos_cons, inner_append, List.append_nil]
  rfl

theorem pos_plain (x p u v) : posGaps ((x::p) ++ (u ++ v)) =
    (before p (u++v)).map (link [x] []) ++
      (inner (x::p) u v ++ later ((x::p)++u) v) := by
  rw [List.cons_append, pos_cons]
  change (gaps _).map _ = _
  rw [gaps_join p, List.map_append, inner_append]
  simp [inner, later, link_comp]

theorem pos_mark (x u w M v) : posGaps (x::u ++ (w ++ M::v)) =
    inner [x] u (w++M::v) ++
      ((posGaps w).map (link (x::u) (M::v)) ++ inner (((x::u)++w)++[M]) v []) := by
  rw [pos_init, later, pos_append, List.map_append, later_cons]
  simp [inner, link_comp]

theorem mem_gaps : (l,r) ∈ gaps w ↔ w = l ++ r := by
  induction w generalizing l with
  | nil =>
    cases l <;> simp [gaps, eq_comm]
  | cons a w ih =>
    rw [gaps, List.mem_cons, List.mem_map]
    cases l with
    | nil => simp [link,eq_comm]
    | cons b l =>
      simp only [Prod.mk.injEq, List.cons_ne_nil, false_and, false_or,
        List.cons_append, List.cons.injEq]
      constructor
      · rintro ⟨⟨s,t⟩,hs,he⟩
        simp [link] at he
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := he
        exact ⟨rfl,ih.mp hs⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨(l,r),ih.mpr rfl,by simp [link]⟩

theorem mem_pos : (l,r) ∈ posGaps w ↔ w = l++r ∧ l ≠ [] := by
  constructor
  · intro h
    have hm : (l,r) ∈ gaps w := by rw [gaps_start]; exact List.mem_cons.mpr (.inr h)
    refine ⟨mem_gaps.mp hm,?_⟩
    cases w with
    | nil => cases h
    | cons a w =>
      obtain ⟨⟨v,t⟩,_,e⟩ := List.mem_map.mp h
      simp [link] at e
      simp [← e.1]
  · rintro ⟨rfl,ne⟩
    have h : (l,r) ∈ gaps (l++r) := mem_gaps.mpr rfl
    rw [gaps_start] at h
    exact (List.mem_cons.mp h).resolve_left (fun e => ne (congrArg Prod.fst e))

theorem mem_before (h : (l,r) ∈ (gaps w).dropLast) : w = l ++ r ∧ r ≠ [] := by
  induction w generalizing l with
  | nil => cases h
  | cons a w ih =>
    have hn : (gaps w).map (link [a] []) ≠ [] := by rw [gaps_start]; simp
    rw [gaps, List.dropLast_cons_of_ne_nil hn, ← List.map_dropLast, List.mem_cons] at h
    rcases h with h|h
    · cases h
      exact ⟨rfl,by simp⟩
    · obtain ⟨⟨s,t⟩,hs,he⟩ := List.mem_map.mp h
      simp [link] at he
      obtain ⟨rfl,rfl⟩ := he
      obtain ⟨e,hn⟩ := ih hs
      exact ⟨by simp [e],hn⟩


abbrev Pred := Seq → Seq → Prop

noncomputable def pick (F : Pred) (xs : List Cut) : List Cut := by
  classical
  exact xs.filter fun q => decide (F q.1 q.2)

variable {F G : Pred} {xs ys : List Cut} {q : Cut}

@[simp] theorem pick_nil (F) : pick F [] = [] := rfl
theorem pick_yes (h : F q.1 q.2) : pick F (q::xs) = q::pick F xs := by
  classical
  simp [pick, h]

theorem pick_no (h : ¬ F q.1 q.2) : pick F (q::xs) = pick F xs := by
  classical
  simp [pick, h]

theorem mem_pick : q ∈ pick F xs ↔ q ∈ xs ∧ F q.1 q.2 := by simp [pick]

theorem pick_append (F xs ys) : pick F (xs++ys) = pick F xs ++ pick F ys := by
  simp [pick]

theorem pick_congr (h : ∀ q ∈ xs, F q.1 q.2 ↔ G q.1 q.2) : pick F xs = pick G xs := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    have hf := h q (by simp)
    have ht := ih fun v hv => h _ (by simp [hv])
    by_cases he : F q.1 q.2
    · rw [pick_yes he, pick_yes (hf.mp he), ht]
    · rw [pick_no he, pick_no (mt hf.mpr he), ht]

theorem pick_map {f : Cut → Cut} (h : ∀ q ∈ xs, F (f q).1 (f q).2 ↔ G q.1 q.2) :
    pick F (xs.map f) = (pick G xs).map f := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    have hf := h q (by simp)
    have ht := ih fun v hv => h _ (by simp [hv])
    rw [List.map_cons]
    by_cases he : G q.1 q.2
    · rw [pick_yes (hf.mpr he), pick_yes he, List.map_cons, ht]
    · rw [pick_no (mt hf.mp he), pick_no he, ht]

theorem pick_len {f g : Cut → Cut}
    (h : ∀ q ∈ xs, F (f q).1 (f q).2 ↔ G (g q).1 (g q).2) :
    (pick F (xs.map f)).length = (pick G (xs.map g)).length := by
  let P : Pred := fun l r => G (g (l,r)).1 (g (l,r)).2
  rw [pick_map (G := P) h, pick_map (G := P) (F := G) (f := g) (xs := xs) (fun _ _ => Iff.rfl), List.length_map, List.length_map]

theorem pick_none (h : ∀ q ∈ xs, ¬F q.1 q.2) : pick F xs = [] := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    rw [pick_no (h q (by simp))]
    exact ih fun v hv => h _ (by simp [hv])

theorem pick_all (h : ∀ q ∈ xs, F q.1 q.2) : pick F xs = xs := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    rw [pick_yes (h q (by simp)), ih fun v hv => h _ (by simp [hv])]

theorem pick_end (w) : pick (fun _ r => r = []) (gaps w) = [(w, [])] := by
  induction w with
  | nil =>
    rw [gaps, pick_yes (by rfl), pick_nil]
  | cons x w ih =>
    rw [gaps, pick_no (by simp)]
    rw [pick_map (G := fun _ r => r = []) (fun q _ => by simp [link]), ih]
    simp [link]

def cascade (f : Cut → List Cut) : List Cut → Prop
  | [] => True
  | a::xs => xs = f a ∧ cascade f xs

def suffixGaps (q : Cut) : List Cut := later q.1 q.2

theorem cascade_inner (p s) : cascade suffixGaps (inner p s []) := by
  induction s generalizing p with
  | nil => rw [inner_nil]; exact ⟨rfl,trivial⟩
  | cons x s ih =>
    rw [inner_later, cascade]
    refine ⟨rfl,?_⟩
    rw [later_cons]
    exact ih _

theorem cascade_later (p s) : cascade suffixGaps (later p s) := by
  have h := cascade_inner p s
  rw [inner_later, cascade] at h
  exact h.2

theorem cascade_pick {f : Cut → List Cut} (h : cascade f xs) (F : Pred) :
    cascade (fun q => pick F (f q)) (pick F xs) := by
  induction xs with
  | nil => trivial
  | cons q xs ih =>
    rw [cascade] at h
    by_cases he : F q.1 q.2
    · rw [pick_yes he, cascade]
      exact ⟨congrArg (pick F) h.1,ih h.2⟩
    · rw [pick_no he]
      exact ih h.2

end History.Geo

end

/- Slots.lean -/
section

namespace History.Geo

def band (keep : Bool) (v : Seq) := if keep then gaps v else posGaps v
def bounds (keep : Bool) (p v : Seq) := (band keep v).map (link p [])

noncomputable def slots (m : Side) (r : Bool) (z : Nat) (keep : Bool) (p v : Seq) :=
  pick (Terminal m r z) (bounds keep p v)

noncomputable def count (m : Side) (r : Bool) (z : Nat) (keep : Bool) (p v : Seq) :=
  (slots m r z keep p v).length

noncomputable def weight (m : Side) (r : Bool) (z : Nat) (w : Seq) :=
  (pick (Terminal m r z) (posGaps w)).length

variable {m : Side} {r keep : Bool} {z x a b c N M : Nat} {l s p t u v w : Seq} {q : Cut}

theorem mem_band : (l,s) ∈ band keep v ↔ v = l ++ s ∧ (keep = false → l ≠ []) := by
  cases keep <;> simp [band, mem_pos, mem_gaps]

theorem mem_bounds : q ∈ bounds keep p v ↔
    ∃ l s, v = l ++ s ∧ (keep = false → l ≠ []) ∧ q = (p++l,s) := by
  unfold bounds
  simp only [List.mem_map]
  constructor
  · rintro ⟨⟨l,s⟩,h,rfl⟩
    exact ⟨l,s,(mem_band.mp h).1,(mem_band.mp h).2,by simp [link]⟩
  · rintro ⟨l,s,h,he,rfl⟩
    exact ⟨(l,s),mem_band.mpr ⟨h,he⟩,by simp [link]⟩

theorem bounds_false (p v) : bounds false p v = later p v := rfl
theorem bounds_true (p v) : bounds true p v = inner p v [] := rfl

theorem cascade_slots (m r z keep p v) :
    cascade (fun q => slots m r z false q.1 q.2) (slots m r z keep p v) := by
  apply cascade_pick (f := suffixGaps)
  cases keep
  · exact cascade_later _ _
  · exact cascade_inner _ _

theorem separate (hd : (l++s).Nodup) : ∀ a ∈ l, a ∉ s :=
  fun a ha hs => (List.nodup_append.mp hd).2.2 a ha a hs rfl

theorem slots_iff (hz : z ≤ x) (hv : Below x v) (hd : ((x::p)++v).Nodup) :
    pick (Eligible m r z) (bounds keep (x::p) v) = slots m r z keep (x::p) v := by
  apply pick_congr
  intro q hq
  obtain ⟨l,s,rfl,_,rfl⟩ := mem_bounds.mp hq
  have hn : ((p++l)++s).Nodup := by
    simpa only [List.append_assoc] using (List.nodup_cons.mp hd).2
  exact lower_eligible hz hv.right (separate hn)

theorem count_ins (m r keep) (hz : z ≤ N) (hv : Below N v) :
    count m r z keep (l ++ N::s) v = count m r z keep (l++s) v := by
  apply pick_len
  rintro ⟨a,b⟩ h
  obtain ⟨rfl,_⟩ := mem_band.mp h
  simp only [link, List.append_assoc, List.cons_append, List.append_nil]
  exact terminal_ins hz hv.right

theorem count_head (m r) (hz : z ≤ x) (hv : Below x v) :
    count m r z false [x] v = weight m r z v := by
  unfold count slots bounds weight
  rw [pick_map (G := Terminal m r z) (by
    rintro ⟨a,b⟩ h
    obtain ⟨rfl,_⟩ := mem_band.mp h
    simp only [link, List.append_nil, List.cons_append, List.nil_append]
    exact front_added hz hv.left hv.right),List.length_map]
  rfl

theorem count_first (h : Terminal m r z l s) :
    count m r z true l s = count m r z false l s + 1 := by
  unfold count slots
  rw [bounds_true, inner_later, pick_yes (q := (l,s)) h, List.length_cons]
  rfl

theorem count_insert_end (m r keep) (hz : z ≤ N) (hv : Below N v) :
    count m r z keep (l++[N]) v = count m r z keep l v := by
  simpa using (count_ins (l := l) (s := []) m r keep hz hv)

theorem count_insert_inside (m r keep) (p t : Seq) (hz : z ≤ N) (hv : Below N v) :
    count m r z keep ((p++(l++N::s))++t) v =
      count m r z keep ((p++(l++s))++t) v := by
  simpa [List.append_assoc] using (count_ins (l := p++l) (s := s++t) m r keep hz hv)

theorem weight_zero (m r z) : weight m r z [] = 0 := rfl

theorem weight_pad (ha : a < z) (hu : Above a u) :
    weight .A r z (a::u) = if r then 0 else weight .A r z u + 1 := by
  unfold weight
  rw [pos_cons]
  cases r with
  | true =>
    have h : pick (Terminal .A true z) (inner [a] u []) = [] := by
      apply pick_none
      intro q h
      obtain ⟨⟨l,s⟩,_,rfl⟩ := List.mem_map.mp h
      intro he
      have := (show Strong z (a::l) (s++[]) from he).1 a (by simp)
      omega
    rw [h]; rfl
  | false =>
    have h : pick (Terminal .A false z) (inner [a] u []) =
        (pick (Terminal .A false z) (gaps u)).map (link [a] []) := by
      apply pick_map
      rintro ⟨l,s⟩ hq
      have hh := (pad_int false ha hu).ok l s (mem_gaps.mp hq)
      simpa only [active_false] using hh
    rw [h, List.length_map, gaps_start, pick_yes (F := Terminal .A false z) (q := ([],u))
      ((active_false.mp (front_ok .A false z u))), List.length_cons]
    rfl

theorem weight_middle (hi : Interior m false z N p u v) :
    (pick (Terminal m false z) (inner p u v)).length = weight m false N u + 1 := by
  unfold inner
  rw [pick_map (G := Terminal m false N) (by
    rintro ⟨l,s⟩ hq
    simpa only [active_false] using hi.ok l s (mem_gaps.mp hq)), List.length_map]
  rw [gaps_start, pick_yes (F := Terminal m false N) (q := ([],u)) (active_false.mp (front_ok m false N u))]
  rfl

theorem weight_strong (m) (hp : High z (x::p)) (hu : Lower (x::p) u)
    (hv : Lower v (x::p)) :
    (pick (Terminal m true z) (inner (x::p) u v)).length = 1 := by
  unfold inner
  rw [pick_map (G := fun _ s => s = []) (by
    rintro ⟨l,s⟩ hq
    have he := mem_gaps.mp hq
    subst u
    exact plain_strong hp hu hv),List.length_map,pick_end]
  rfl

theorem weight_fence (f : Fence x M u w) (z : Nat) (v) :
    (pick (Terminal .A true z) (inner [x] u (w++M::v))).length = 0 := by
  rw [pick_none]
  · rfl
  · intro q h
    obtain ⟨⟨l,s⟩,_,rfl⟩ := List.mem_map.mp h
    intro ht
    have hs : Strong z (x::l) (s++(w++M::v)) := ht
    have := hs.2 M (by simp) x (by simp)
    exact Nat.lt_asymm this f.xm


theorem Terminal.eligible (he : Terminal m r z l s) : Eligible m r z l s := by
  cases r with
  | false => exact active_false.mpr he
  | true => exact Strong.eligible he

theorem early_dead (h : Block r x p u v) {F : Pred}
    (he : ∀ {l s}, F l s → Eligible .B r 0 l s) :
    pick F ((before p (u++v)).map (link [x] [])) = [] := by
  apply pick_none
  intro q hq
  obtain ⟨q0,hq0,rfl⟩ := List.mem_map.mp hq
  obtain ⟨⟨l,s⟩,hs,rfl⟩ := List.mem_map.mp hq0
  obtain ⟨rfl,hn⟩ := mem_before hs
  simp only [link,List.cons_append,List.nil_append,List.append_nil]
  exact fun hh => h.dead hn (he hh)

theorem middle_dead (f : Fence x M u w) {F : Pred}
    (he : ∀ {l s}, F l s → Basic .A l s) :
    pick F ((posGaps w).map (link (x::u) (M::v))) = [] := by
  apply pick_none
  intro q hq
  obtain ⟨⟨l,s⟩,hs,rfl⟩ := List.mem_map.mp hq
  obtain ⟨rfl,hn⟩ := mem_pos.mp hs
  exact fun hh => f.dead hn (he hh)

theorem weight_init (r) (hz : z ≤ x) (hu : Above x u) (hv : Below x v) :
    weight .A r z (x::u ++ v) =
      if r then count .A r z false (x::u) v + 1
      else weight .A r 0 u + 1 + count .A r z false (x::u) v := by
  unfold weight
  rw [pos_init,pick_append,List.length_append]
  cases r with
  | false =>
    rw [weight_middle (init_int false hz hu hv)]
    rfl
  | true =>
    have hp : High z [x] := by simpa [High]
    have hi : Lower [x] u := by simpa [Lower,Above]
    have hs : Lower v [x] := by simpa [Lower,Below]
    rw [weight_strong _ hp hi hs,Nat.add_comm]
    rfl

theorem weight_mark (r) (hz : z ≤ x) (f : Fence x M u w) (hv : Below x v) :
    weight .A r z (x::u ++ (w++M::v)) =
      if r then count .A r z true (((x::u)++w)++[M]) v
      else weight .A r M u + 1 + count .A r z true (((x::u)++w)++[M]) v := by
  unfold weight
  rw [pos_mark,pick_append,pick_append,middle_dead f (fun h => h.eligible.1),
    List.nil_append,List.length_append]
  cases r with
  | false =>
    rw [weight_middle (f.interior false hz hv)]
    rfl
  | true =>
    rw [weight_fence f, Nat.zero_add]
    rfl

theorem weight_node (h : Block r x p u v) :
    weight .B r 0 ((x::p) ++ (u++v)) =
      if r then count .B r 0 false ((x::p)++u) v + 1
      else weight .B r 0 u + 1 + count .B r 0 false ((x::p)++u) v := by
  unfold weight
  rw [pos_plain,pick_append,early_dead h Terminal.eligible,List.nil_append,
    pick_append,List.length_append]
  cases r with
  | false =>
    rw [weight_middle h.interior]
    rfl
  | true =>
    rw [weight_strong _ (fun _ _ => Nat.zero_le _) h.above (h.strong rfl),Nat.add_comm]
    rfl

end History.Geo

end

/- Real.lean -/
section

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

end

/- Transitions.lean -/
section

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

end

/- Simulation.lean -/
section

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

end

/- PatternAvoidance.lean -/
section

namespace Wilf

/-- Values are zero based. The pattern labels only specify relative order. -/
structure Permutation (n : Nat) where
  values : Fin n → Fin n
  inverse : Fin n → Fin n
  inverse_values : ∀ i, inverse (values i) = i
  values_inverse : ∀ i, values (inverse i) = i

def Permutation.read {n : Nat} (p : Permutation n) (i : Nat) : Nat :=
  if h : i < n then (p.values ⟨i, h⟩).val else 0

/-- An order-isomorphic subsequence, specified by its increasing positions. -/
def Contains (n : Nat) (p : Nat → Nat) (pattern : List Nat) : Prop :=
  ∃ f : Fin pattern.length → Nat,
    (∀ i j, i < j → f i < f j) ∧
    (∀ i, f i < n) ∧
    ∀ i j, (pattern.get i < pattern.get j) ↔ (p (f i) < p (f j))

def Avoids {n : Nat} (p : Permutation n) (pattern : List Nat) : Prop :=
  ¬ Contains n p.read pattern

abbrev A (n : Nat) :=
  {p : Permutation n // Avoids p [2, 1, 4, 3] ∧ Avoids p [2, 4, 6, 1, 3, 5]}

abbrev B (n : Nat) := {p : Permutation n // Avoids p [2, 4, 1, 3]}

/-- The preservation question for the two classes, without refinements. -/
def PreservingBijection (n : Nat) : Prop :=
  ∃ (forward : A n → B n) (backward : B n → A n),
    (∀ p, backward (forward p) = p) ∧
    (∀ p, forward (backward p) = p) ∧
    ∀ p, Avoids p.val [3, 1, 4, 2] ↔ Avoids (forward p).val [3, 1, 4, 2]

def Has3142 (n : Nat) (p : Nat → Nat) : Prop :=
  ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < n ∧
    p b < p d ∧ p d < p a ∧ p a < p c

def Has2143 (n : Nat) (p : Nat → Nat) : Prop :=
  ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < n ∧
    p b < p a ∧ p a < p d ∧ p d < p c

def Has246135 (n : Nat) (p : Nat → Nat) : Prop :=
  ∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ f < n ∧
    p d < p a ∧ p a < p e ∧ p e < p b ∧ p b < p f ∧ p f < p c

def Has2413 (n : Nat) (p : Nat → Nat) : Prop :=
  ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < n ∧
    p c < p a ∧ p a < p d ∧ p d < p b

theorem contains3142_iff (n : Nat) (p : Nat → Nat) :
    Contains n p [3, 1, 4, 2] ↔ Has3142 n p := by
  constructor
  · rintro ⟨f, increasing, bound, rank⟩
    exact ⟨f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩, f ⟨3, by decide⟩,
      increasing ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide), increasing ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide), increasing ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide),
      bound ⟨3, by decide⟩, (rank ⟨1, by decide⟩ ⟨3, by decide⟩).mp (by decide), (rank ⟨3, by decide⟩ ⟨0, by decide⟩).mp (by decide),
      (rank ⟨0, by decide⟩ ⟨2, by decide⟩).mp (by decide)⟩
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hdn, hbd, hda, hac⟩
    let f : Fin 4 → Nat := fun i => match i.val with | 0 => a | 1 => b | 2 => c | _ => d
    have cases4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      have hi := i.isLt
      have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
      rcases h with h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i j hij
      rcases cases4 i with rfl | rfl | rfl | rfl <;>
        rcases cases4 j with rfl | rfl | rfl | rfl <;>
        simp (config := { decide := true }) [f] at hij ⊢ <;> omega
    · intro i
      rcases cases4 i with rfl | rfl | rfl | rfl <;> simp [f] <;> omega
    · intro i j
      rcases cases4 i with rfl | rfl | rfl | rfl <;>
        rcases cases4 j with rfl | rfl | rfl | rfl <;>
        simp (config := { decide := true }) [f] <;> omega

theorem contains2143_iff (n : Nat) (p : Nat → Nat) :
    Contains n p [2, 1, 4, 3] ↔ Has2143 n p := by
  constructor
  · rintro ⟨f, increasing, bound, rank⟩
    exact ⟨f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩, f ⟨3, by decide⟩,
      increasing ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide),
      increasing ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide),
      increasing ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide),
      bound ⟨3, by decide⟩,
      (rank ⟨1, by decide⟩ ⟨0, by decide⟩).mp (by decide),
      (rank ⟨0, by decide⟩ ⟨3, by decide⟩).mp (by decide),
      (rank ⟨3, by decide⟩ ⟨2, by decide⟩).mp (by decide)⟩
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hdn, hba, had, hdc⟩
    let f : Fin 4 → Nat := fun i => match i.val with | 0 => a | 1 => b | 2 => c | _ => d
    have cases4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      have hi := i.isLt
      have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
      rcases h with h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i j hij
      rcases cases4 i with rfl | rfl | rfl | rfl <;>
        rcases cases4 j with rfl | rfl | rfl | rfl <;>
        simp (config := { decide := true }) [f] at hij ⊢ <;> omega
    · intro i
      rcases cases4 i with rfl | rfl | rfl | rfl <;> simp [f] <;> omega
    · intro i j
      rcases cases4 i with rfl | rfl | rfl | rfl <;>
        rcases cases4 j with rfl | rfl | rfl | rfl <;>
        simp (config := { decide := true }) [f] <;> omega

theorem contains246135_iff (n : Nat) (p : Nat → Nat) :
    Contains n p [2, 4, 6, 1, 3, 5] ↔ Has246135 n p := by
  constructor
  · rintro ⟨f, increasing, bound, rank⟩
    exact ⟨f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩,
      f ⟨3, by decide⟩, f ⟨4, by decide⟩, f ⟨5, by decide⟩,
      increasing ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide),
      increasing ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide),
      increasing ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide),
      increasing ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide),
      increasing ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide),
      bound ⟨5, by decide⟩,
      (rank ⟨3, by decide⟩ ⟨0, by decide⟩).mp (by decide),
      (rank ⟨0, by decide⟩ ⟨4, by decide⟩).mp (by decide),
      (rank ⟨4, by decide⟩ ⟨1, by decide⟩).mp (by decide),
      (rank ⟨1, by decide⟩ ⟨5, by decide⟩).mp (by decide),
      (rank ⟨5, by decide⟩ ⟨2, by decide⟩).mp (by decide)⟩
  · rintro ⟨a, b, c, d, e, fpos, hab, hbc, hcd, hde, hef, hfn,
      hda, hae, heb, hbf, hfc⟩
    let f : Fin 6 → Nat := fun i =>
      match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => fpos
    have cases6 (i : Fin 6) :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
      have hi := i.isLt
      have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
          i.val = 4 ∨ i.val = 5 := by omega
      rcases h with h | h | h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h)))))
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i j hij
      rcases cases6 i with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases cases6 j with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (config := { decide := true }) [f] at hij ⊢ <;> omega
    · intro i
      rcases cases6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [f] <;> omega
    · intro i j
      rcases cases6 i with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases cases6 j with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (config := { decide := true }) [f] <;> omega

theorem contains2413_iff (n : Nat) (p : Nat → Nat) :
    Contains n p [2, 4, 1, 3] ↔ Has2413 n p := by
  constructor
  · rintro ⟨f, increasing, bound, rank⟩
    exact ⟨f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩, f ⟨3, by decide⟩,
      increasing ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide),
      increasing ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide),
      increasing ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide),
      bound ⟨3, by decide⟩,
      (rank ⟨2, by decide⟩ ⟨0, by decide⟩).mp (by decide),
      (rank ⟨0, by decide⟩ ⟨3, by decide⟩).mp (by decide),
      (rank ⟨3, by decide⟩ ⟨1, by decide⟩).mp (by decide)⟩
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hdn, hca, had, hdb⟩
    let f : Fin 4 → Nat := fun i => match i.val with | 0 => a | 1 => b | 2 => c | _ => d
    have cases4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      have hi := i.isLt
      have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
      rcases h with h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i j hij
      rcases cases4 i with rfl | rfl | rfl | rfl <;>
        rcases cases4 j with rfl | rfl | rfl | rfl <;>
        simp (config := { decide := true }) [f] at hij ⊢ <;> omega
    · intro i
      rcases cases4 i with rfl | rfl | rfl | rfl <;> simp [f] <;> omega
    · intro i j
      rcases cases4 i with rfl | rfl | rfl | rfl <;>
        rcases cases4 j with rfl | rfl | rfl | rfl <;>
        simp (config := { decide := true }) [f] <;> omega

/-- Insert value `m` after precisely `gap` old positions. -/
def insert (p : Nat → Nat) (gap m i : Nat) : Nat :=
  if i < gap then p i else if i = gap then m else p (i - 1)

private def shifted (gap i : Nat) : Nat := if i < gap then i else i + 1

theorem shifted_lt_iff {gap i j : Nat} : shifted gap i < shifted gap j ↔ i < j := by
  unfold shifted
  split <;> split <;> omega

/-- A shifted old position is before the new gap exactly when it was already
to the left of the gap. -/
theorem shifted_lt_gap_iff {gap i : Nat} : shifted gap i < gap ↔ i < gap := by
  unfold shifted
  split <;> omega

/-- An old position shifted to the right of the new gap was originally at or
to its right. -/
theorem gap_lt_shifted_iff {gap i : Nat} : gap < shifted gap i ↔ gap ≤ i := by
  unfold shifted
  split <;> omega

private theorem shifted_strict {gap i j : Nat} (h : i < j) :
    shifted gap i < shifted gap j := by
  unfold shifted
  split <;> split <;> omega

private theorem shifted_bound {gap n i : Nat} (h : i < n) : shifted gap i < n + 1 := by
  unfold shifted
  split <;> omega

private theorem insert_shifted (p : Nat → Nat) (gap m i : Nat) :
    insert p gap m (shifted gap i) = p i := by
  by_cases h : i < gap
  · simp [insert, shifted, h]
  · have h' : ¬i + 1 < gap := by omega
    have h'' : i + 1 ≠ gap := by omega
    simp [insert, shifted, h, h', h'']

private def unshifted (gap i : Nat) : Nat := if i < gap then i else i - 1

private theorem unshifted_strict {gap i j : Nat} (h : i < j)
    (hi : i ≠ gap) (hj : j ≠ gap) : unshifted gap i < unshifted gap j := by
  unfold unshifted
  split <;> split <;> omega

private theorem unshifted_bound {gap n i : Nat}
    (hg : gap ≤ n) (h : i < n + 1) (hi : i ≠ gap) : unshifted gap i < n := by
  unfold unshifted
  split <;> omega

private theorem insert_unshifted (p : Nat → Nat) (gap m i : Nat) (hi : i ≠ gap) :
    insert p gap m i = p (unshifted gap i) := by
  by_cases h : i < gap <;> simp [insert, unshifted, h, hi]

/-- A new `3142` uses the inserted maximum in its third position. The other
three old positions are ordered around the gap with values of ranks 3, 1, 2. -/
theorem insert_max_3142_iff {n gap m : Nat} {p : Nat → Nat}
    (hg : gap ≤ n) (hm : ∀ i, i < n → p i < m) :
    Has3142 (n + 1) (insert p gap m) ↔
      Has3142 n p ∨
        ∃ a b d, a < b ∧ b < gap ∧ gap ≤ d ∧ d < n ∧ p b < p d ∧ p d < p a := by
  constructor
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hdn, hbd, hda, hac⟩
    have not_c_at_gap (i : Nat) (hi : i ≠ gap) (hin : i < n + 1) :
        insert p gap m i < m := by
      rw [insert_unshifted p gap m i hi]
      exact hm _ (unshifted_bound hg hin hi)
    have at_gap : insert p gap m gap = m := by simp [insert]
    have ha : a ≠ gap := by
      intro heq
      have hc : c ≠ gap := by omega
      rw [heq, at_gap] at hac
      exact Nat.not_lt_of_ge (Nat.le_of_lt (not_c_at_gap c hc (by omega))) hac
    have hb : b ≠ gap := by
      intro heq
      have hc : c ≠ gap := by omega
      rw [heq, at_gap] at hbd
      exact Nat.not_lt_of_ge (Nat.le_of_lt (not_c_at_gap c hc (by omega)))
        (Nat.lt_trans hbd (Nat.lt_trans hda hac))
    have hd : d ≠ gap := by
      intro heq
      have hc : c ≠ gap := by omega
      rw [heq, at_gap] at hda
      exact Nat.not_lt_of_ge (Nat.le_of_lt (not_c_at_gap c hc (by omega)))
        (Nat.lt_trans hda hac)
    by_cases hc : c = gap
    · right
      have hal : a < gap := by omega
      have hbl : b < gap := by omega
      have hdr : ¬d < gap := by omega
      refine ⟨a, b, d - 1, hab, hbl, by omega, by omega, ?_, ?_⟩
      · simpa [insert, hbl, hdr, hd] using hbd
      · simpa [insert, hal, hdr, hd] using hda
    · left
      exact ⟨unshifted gap a, unshifted gap b, unshifted gap c, unshifted gap d,
        unshifted_strict hab ha hb, unshifted_strict hbc hb hc, unshifted_strict hcd hc hd,
        unshifted_bound hg hdn hd,
        by simpa only [insert_unshifted p gap m b hb, insert_unshifted p gap m d hd] using hbd,
        by simpa only [insert_unshifted p gap m d hd, insert_unshifted p gap m a ha] using hda,
        by simpa only [insert_unshifted p gap m a ha, insert_unshifted p gap m c hc] using hac⟩
  · rintro (⟨a, b, c, d, hab, hbc, hcd, hdn, hbd, hda, hac⟩ |
        ⟨a, b, d, hab, hbg, hgd, hdn, hbd, hda⟩)
    · exact ⟨shifted gap a, shifted gap b, shifted gap c, shifted gap d,
        shifted_strict hab, shifted_strict hbc, shifted_strict hcd, shifted_bound hdn,
        by simpa only [insert_shifted] using hbd,
        by simpa only [insert_shifted] using hda,
        by simpa only [insert_shifted] using hac⟩
    · have hal : a < gap := by omega
      have hdr : ¬d + 1 < gap := by omega
      have hd : d + 1 ≠ gap := by omega
      refine ⟨a, b, gap, d + 1, hab, hbg, by omega, by omega, ?_, ?_, ?_⟩
      · simpa [insert, hbg, hdr, hd] using hbd
      · simpa [insert, hal, hdr, hd] using hda
      · simpa [insert, hal] using hm a (by omega)

/-- A new `2143` obstruction at `gap` uses the inserted maximum in
position 3. The old entries then form the `213` witness b<a<d. -/
theorem insert_max_2143_iff {n gap m : Nat} {p : Nat → Nat}
    (hg : gap ≤ n) (hm : ∀ i, i < n → p i < m) :
    Has2143 (n + 1) (insert p gap m) ↔
      Has2143 n p ∨
        ∃ a b d, a < b ∧ b < gap ∧ gap ≤ d ∧ d < n ∧ p b < p a ∧ p a < p d := by
  constructor
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hdn, hba, had, hdc⟩
    have not_at_gap (i : Nat) (hi : i ≠ gap) (hin : i < n + 1) :
        insert p gap m i < m := by
      rw [insert_unshifted p gap m i hi]
      exact hm _ (unshifted_bound hg hin hi)
    have at_gap : insert p gap m gap = m := by simp [insert]
    have ha : a ≠ gap := by
      intro heq
      have hd : d ≠ gap := by omega
      rw [heq, at_gap] at had
      exact Nat.not_lt_of_ge (Nat.le_of_lt (not_at_gap d hd (by omega))) had
    have hb : b ≠ gap := by
      intro heq
      have ha' : a ≠ gap := by omega
      rw [heq, at_gap] at hba
      exact Nat.not_lt_of_ge (Nat.le_of_lt (not_at_gap a ha' (by omega))) hba
    have hd : d ≠ gap := by
      intro heq
      have hc : c ≠ gap := by omega
      rw [heq, at_gap] at hdc
      exact Nat.not_lt_of_ge (Nat.le_of_lt (not_at_gap c hc (by omega))) hdc
    by_cases hc : c = gap
    · right
      have hal : a < gap := by omega
      have hbl : b < gap := by omega
      have hdr : ¬d < gap := by omega
      refine ⟨a, b, d - 1, hab, hbl, by omega, by omega, ?_, ?_⟩
      · simpa [insert, hbl, hal, hdr, hd] using hba
      · simpa [insert, hal, hdr, hd] using had
    · left
      exact ⟨unshifted gap a, unshifted gap b, unshifted gap c, unshifted gap d,
        unshifted_strict hab ha hb, unshifted_strict hbc hb hc,
        unshifted_strict hcd hc hd, unshifted_bound hg hdn hd,
        by simpa only [insert_unshifted p gap m b hb, insert_unshifted p gap m a ha] using hba,
        by simpa only [insert_unshifted p gap m a ha, insert_unshifted p gap m d hd] using had,
        by simpa only [insert_unshifted p gap m d hd, insert_unshifted p gap m c hc] using hdc⟩
  · rintro (⟨a, b, c, d, hab, hbc, hcd, hdn, hba, had, hdc⟩ |
        ⟨a, b, d, hab, hbg, hgd, hdn, hba, had⟩)
    · exact ⟨shifted gap a, shifted gap b, shifted gap c, shifted gap d,
        shifted_strict hab, shifted_strict hbc, shifted_strict hcd, shifted_bound hdn,
        by simpa only [insert_shifted] using hba,
        by simpa only [insert_shifted] using had,
        by simpa only [insert_shifted] using hdc⟩
    · have hal : a < gap := by omega
      have hdr : ¬d + 1 < gap := by omega
      have hd : d + 1 ≠ gap := by omega
      refine ⟨a, b, gap, d + 1, hab, hbg, by omega, by omega, ?_, ?_, ?_⟩
      · simpa [insert, hbg, hal, hdr, hd] using hba
      · simpa [insert, hal, hdr, hd] using had
      · simpa [insert, hal, hdr, hd] using hm d hdn

/-- A new `246135` obstruction at `gap` uses the inserted maximum in
position 3. The five old entries then have ranks 2,4,1,3,5. -/
theorem insert_max_246135_iff {n gap m : Nat} {p : Nat → Nat}
    (hg : gap ≤ n) (hm : ∀ i, i < n → p i < m) :
    Has246135 (n + 1) (insert p gap m) ↔
      Has246135 n p ∨
        ∃ a b d e fpos, a < b ∧ b < gap ∧ gap ≤ d ∧ d < e ∧ e < fpos ∧ fpos < n ∧
          p d < p a ∧ p a < p e ∧ p e < p b ∧ p b < p fpos := by
  constructor
  · rintro ⟨a, b, c, d, e, fpos, hab, hbc, hcd, hde, hef, hfn,
      hda, hae, heb, hbf, hfc⟩
    have not_at_gap (i : Nat) (hi : i ≠ gap) (hin : i < n + 1) :
        insert p gap m i < m := by
      rw [insert_unshifted p gap m i hi]
      exact hm _ (unshifted_bound hg hin hi)
    have at_gap : insert p gap m gap = m := by simp [insert]
    have ha : a ≠ gap := by
      intro heq
      have he : e ≠ gap := by omega
      rw [heq, at_gap] at hae
      exact Nat.not_lt_of_ge (Nat.le_of_lt (not_at_gap e he (by omega))) hae
    have hb : b ≠ gap := by
      intro heq
      have hf : fpos ≠ gap := by omega
      rw [heq, at_gap] at hbf
      exact Nat.not_lt_of_ge (Nat.le_of_lt (not_at_gap fpos hf (by omega))) hbf
    have hd : d ≠ gap := by
      intro heq
      rw [heq, at_gap] at hda
      exact Nat.not_lt_of_ge (Nat.le_of_lt (not_at_gap a ha (by omega))) hda
    have he : e ≠ gap := by
      intro heq
      have hb' : b ≠ gap := by omega
      rw [heq, at_gap] at heb
      exact Nat.not_lt_of_ge (Nat.le_of_lt (not_at_gap b hb' (by omega))) heb
    have hf : fpos ≠ gap := by
      intro heq
      have hc : c ≠ gap := by omega
      rw [heq, at_gap] at hfc
      exact Nat.not_lt_of_ge (Nat.le_of_lt (not_at_gap c hc (by omega))) hfc
    by_cases hc : c = gap
    · right
      have hal : a < gap := by omega
      have hbl : b < gap := by omega
      have hdr : ¬d < gap := by omega
      have her : ¬e < gap := by omega
      have hfr : ¬fpos < gap := by omega
      refine ⟨a, b, d - 1, e - 1, fpos - 1, hab, hbl, by omega, by omega, by omega, by omega,
        ?_, ?_, ?_, ?_⟩
      · simpa [insert, hal, hdr, hd] using hda
      · simpa [insert, hal, her, he] using hae
      · simpa [insert, her, he, hbl, hb] using heb
      · simpa [insert, hbl, hfr, hf] using hbf
    · left
      exact ⟨unshifted gap a, unshifted gap b, unshifted gap c,
        unshifted gap d, unshifted gap e, unshifted gap fpos,
        unshifted_strict hab ha hb, unshifted_strict hbc hb hc,
        unshifted_strict hcd hc hd, unshifted_strict hde hd he,
        unshifted_strict hef he hf, unshifted_bound hg hfn hf,
        by simpa only [insert_unshifted p gap m d hd, insert_unshifted p gap m a ha] using hda,
        by simpa only [insert_unshifted p gap m a ha, insert_unshifted p gap m e he] using hae,
        by simpa only [insert_unshifted p gap m e he, insert_unshifted p gap m b hb] using heb,
        by simpa only [insert_unshifted p gap m b hb, insert_unshifted p gap m fpos hf] using hbf,
        by simpa only [insert_unshifted p gap m fpos hf, insert_unshifted p gap m c hc] using hfc⟩
  · rintro (⟨a, b, c, d, e, fpos, hab, hbc, hcd, hde, hef, hfn,
        hda, hae, heb, hbf, hfc⟩ |
        ⟨a, b, d, e, fpos, hab, hbg, hgd, hde, hef, hfn, hda, hae, heb, hbf⟩)
    · exact ⟨shifted gap a, shifted gap b, shifted gap c,
        shifted gap d, shifted gap e, shifted gap fpos,
        shifted_strict hab, shifted_strict hbc, shifted_strict hcd,
        shifted_strict hde, shifted_strict hef, shifted_bound hfn,
        by simpa only [insert_shifted] using hda,
        by simpa only [insert_shifted] using hae,
        by simpa only [insert_shifted] using heb,
        by simpa only [insert_shifted] using hbf,
        by simpa only [insert_shifted] using hfc⟩
    · have hal : a < gap := by omega
      have hdr : ¬d + 1 < gap := by omega
      have hde' : ¬e + 1 < gap := by omega
      have hfp : ¬fpos + 1 < gap := by omega
      have hd' : d + 1 ≠ gap := by omega
      have he' : e + 1 ≠ gap := by omega
      have hf' : fpos + 1 ≠ gap := by omega
      refine ⟨a, b, gap, d + 1, e + 1, fpos + 1, hab, hbg, by omega,
        by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [insert, hal, hdr, hd'] using hda
      · simpa [insert, hal, hde', he'] using hae
      · simpa [insert, hde', he', hbg] using heb
      · simpa [insert, hbg, hfp, hf'] using hbf
      · simpa [insert, hfp, hf'] using hm fpos (by omega)

/-- A new `2413` obstruction at `gap` uses the inserted maximum in
position 2. The old entries have values c<a<d. -/
theorem insert_max_2413_iff {n gap m : Nat} {p : Nat → Nat}
    (hg : gap ≤ n) (hm : ∀ i, i < n → p i < m) :
    Has2413 (n + 1) (insert p gap m) ↔
      Has2413 n p ∨
        ∃ a c d, a < gap ∧ gap ≤ c ∧ c < d ∧ d < n ∧
          p c < p a ∧ p a < p d := by
  constructor
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hdn, hca, had, hdb⟩
    have not_at_gap (i : Nat) (hi : i ≠ gap) (hin : i < n + 1) :
        insert p gap m i < m := by
      rw [insert_unshifted p gap m i hi]
      exact hm _ (unshifted_bound hg hin hi)
    have at_gap : insert p gap m gap = m := by simp [insert]
    have ha : a ≠ gap := by
      intro heq
      have hd : d ≠ gap := by omega
      rw [heq, at_gap] at had
      exact Nat.not_lt_of_ge (Nat.le_of_lt (not_at_gap d hd (by omega))) had
    have hc : c ≠ gap := by
      intro heq
      rw [heq, at_gap] at hca
      exact Nat.not_lt_of_ge (Nat.le_of_lt (not_at_gap a ha (by omega))) hca
    have hd : d ≠ gap := by
      intro heq
      have hb : b ≠ gap := by omega
      rw [heq, at_gap] at hdb
      exact Nat.not_lt_of_ge (Nat.le_of_lt (not_at_gap b hb (by omega))) hdb
    by_cases hb : b = gap
    · right
      have hal : a < gap := by omega
      have hcr : ¬c < gap := by omega
      have hdr : ¬d < gap := by omega
      refine ⟨a, c - 1, d - 1, hal, by omega, by omega, by omega, ?_, ?_⟩
      · simpa [insert, hcr, hc, hal] using hca
      · simpa [insert, hdr, hd, hal] using had
    · left
      exact ⟨unshifted gap a, unshifted gap b, unshifted gap c, unshifted gap d,
        unshifted_strict hab ha hb, unshifted_strict hbc hb hc,
        unshifted_strict hcd hc hd, unshifted_bound hg hdn hd,
        by simpa only [insert_unshifted p gap m c hc, insert_unshifted p gap m a ha] using hca,
        by simpa only [insert_unshifted p gap m a ha, insert_unshifted p gap m d hd] using had,
        by simpa only [insert_unshifted p gap m d hd, insert_unshifted p gap m b hb] using hdb⟩
  · rintro (⟨a, b, c, d, hab, hbc, hcd, hdn, hca, had, hdb⟩ |
        ⟨a, c, d, hag, hgc, hcd, hdn, hca, had⟩)
    · exact ⟨shifted gap a, shifted gap b, shifted gap c, shifted gap d,
        shifted_strict hab, shifted_strict hbc, shifted_strict hcd, shifted_bound hdn,
        by simpa only [insert_shifted] using hca,
        by simpa only [insert_shifted] using had,
        by simpa only [insert_shifted] using hdb⟩
    · have hbl : ¬gap < gap := by omega
      have hcp : ¬c + 1 < gap := by omega
      have hdp : ¬d + 1 < gap := by omega
      have hc' : c + 1 ≠ gap := by omega
      have hd' : d + 1 ≠ gap := by omega
      refine ⟨a, gap, c + 1, d + 1, hag, by omega, by omega, by omega, ?_, ?_, ?_⟩
      · simpa [insert, hcp, hc', hag] using hca
      · simpa [insert, hdp, hd', hag] using had
      · simpa [insert, hdp, hd'] using hm d hdn

/-- A skew cut has every left value greater than every right value. -/
def SkewCut (n : Nat) (p : Nat → Nat) (gap : Nat) : Prop :=
  ∀ b d, b < gap → gap ≤ d → d < n → p d < p b

theorem skew_cut_preserves_3142_avoidance {n gap m : Nat} {p : Nat → Nat}
    (hg : gap ≤ n) (hm : ∀ i, i < n → p i < m) (hs : SkewCut n p gap)
    (avoid : ¬ Contains n p [3, 1, 4, 2]) :
    ¬ Contains (n + 1) (insert p gap m) [3, 1, 4, 2] := by
  intro ho
  rcases (insert_max_3142_iff hg hm).mp ((contains3142_iff _ _).mp ho) with old | witness
  · exact avoid ((contains3142_iff _ _).mpr old)
  · obtain ⟨_, b, d, _, hbg, hgd, hdn, hbd, _⟩ := witness
    exact Nat.lt_asymm hbd (hs b d hbg hgd hdn)

/-- In the bottom group of a final-reset segment, all entries to the right
of the gap lie below the first entry. A new maximum is legal for `3142`
exactly at a skew cut. -/
theorem bottom_cut_iff_skew_cut {n gap m : Nat} {p : Nat → Nat}
    (hg : gap ≤ n) (hm : ∀ i, i < n → p i < m)
    (distinct : ∀ i j, i < j → j < n → p i ≠ p j)
    (right_below_first : ∀ d, gap ≤ d → d < n → p d < p 0)
    (avoid : ¬ Contains n p [3, 1, 4, 2]) :
    (¬ Contains (n + 1) (insert p gap m) [3, 1, 4, 2]) ↔ SkewCut n p gap := by
  constructor
  · intro legal b d hbg hgd hdn
    by_cases hdb : p d < p b
    · exact hdb
    · have hbd : p b < p d := by
        have hne := distinct b d (by omega) hdn
        omega
      have hfirst := right_below_first d hgd hdn
      have hb : 0 < b := by
        by_cases hzero : b = 0
        · rw [hzero] at hbd
          omega
        · omega
      have witness : ∃ a b d, a < b ∧ b < gap ∧ gap ≤ d ∧ d < n ∧
          p b < p d ∧ p d < p a := ⟨0, b, d, hb, hbg, hgd, hdn, hbd, hfirst⟩
      exact False.elim (legal ((contains3142_iff _ _).mpr ((insert_max_3142_iff hg hm).mpr (Or.inr witness))))
  · intro skew
    exact skew_cut_preserves_3142_avoidance hg hm skew avoid


end Wilf

namespace Wilf

private theorem unshifted_shifted_local {gap i : Nat} :
    unshifted gap (shifted gap i) = i := by
  by_cases h : i < gap
  · simp [unshifted, shifted, h]
  · simp [unshifted, shifted, h] <;> omega

private theorem shifted_unshifted_local {gap i : Nat} (hi : i ≠ gap) :
    shifted gap (unshifted gap i) = i := by
  by_cases h : i < gap
  · simp [shifted, unshifted, h]
  · have h' : ¬ i - 1 < gap := by omega
    simp [shifted, unshifted, h, h']
    omega

private theorem shifted_ne_gap_local {gap i : Nat} : shifted gap i ≠ gap := by
  unfold shifted
  split <;> omega

def insertPermutationValues {n : Nat} (p : Permutation n) (gap : Nat) (hg : gap ≤ n) :
    Fin (n + 1) → Fin (n + 1) := fun i =>
  if h : i.val = gap then ⟨n, by omega⟩
  else Fin.castSucc (p.values ⟨unshifted gap i.val, unshifted_bound hg i.isLt h⟩)

def insertPermutationInverse {n : Nat} (p : Permutation n) (gap : Nat) (hg : gap ≤ n) :
    Fin (n + 1) → Fin (n + 1) := fun j =>
  if h : j.val = n then ⟨gap, by omega⟩
  else
    let oldValue : Fin n := ⟨j.val, by omega⟩
    ⟨shifted gap (p.inverse oldValue).val, shifted_bound (p.inverse oldValue).isLt⟩

def insertPermutation {n : Nat} (p : Permutation n) (gap : Nat) (hg : gap ≤ n) :
    Permutation (n + 1) where
  values := insertPermutationValues p gap hg
  inverse := insertPermutationInverse p gap hg
  inverse_values := by
    intro i
    apply Fin.ext
    by_cases hgap : i.val = gap
    · simp [insertPermutationValues, insertPermutationInverse, hgap]
    · let oldIndex : Fin n := ⟨unshifted gap i.val, unshifted_bound hg i.isLt hgap⟩
      have hval : (p.values oldIndex).val < n := (p.values oldIndex).isLt
      have hnot : (p.values oldIndex).val ≠ n := by omega
      simp [insertPermutationValues, insertPermutationInverse, hgap, oldIndex,
        hnot, p.inverse_values, shifted_unshifted_local hgap]
  values_inverse := by
    intro j
    apply Fin.ext
    by_cases hmax : j.val = n
    · simp [insertPermutationValues, insertPermutationInverse, hmax]
    · let oldValue : Fin n := ⟨j.val, by omega⟩
      have hshift : shifted gap (p.inverse oldValue).val ≠ gap := shifted_ne_gap_local
      simp [insertPermutationValues, insertPermutationInverse, hmax, oldValue,
        hshift, unshifted_shifted_local, p.values_inverse]

theorem insertPermutation_read {n : Nat} (p : Permutation n) (gap : Nat)
    (hg : gap ≤ n) (i : Nat) :
    (insertPermutation p gap hg).read i = insert p.read gap n i := by
  by_cases hi : i < n + 1
  · by_cases hgap : i = gap
    · subst i
      have hgaplt : gap < n + 1 := by omega
      simp [Permutation.read, insertPermutation, insertPermutationValues, insert, hgaplt]
    · by_cases hleft : i < gap
      · have hin : i < n := by omega
        simp [Permutation.read, insertPermutation, insertPermutationValues, insert,
          hi, hgap, hleft, unshifted, hin]
      · have hright : gap < i := by omega
        have hin : i - 1 < n := by omega
        simp [Permutation.read, insertPermutation, insertPermutationValues, insert,
          hi, hgap, hleft, unshifted, hin]
  · have hgt : n < i := by omega
    have hgaplt : gap < i := by omega
    have hnot : ¬ i < gap := by omega
    have hneq : i ≠ gap := by omega
    have hread : ¬ i - 1 < n := by omega
    simp [Permutation.read, insert, hi, hnot, hneq, hread]

theorem insertPermutation_has3142_iff {n : Nat} (p : Permutation n) (gap : Nat)
    (hg : gap ≤ n) :
    Has3142 (n + 1) (insertPermutation p gap hg).read ↔
      Has3142 n p.read ∨
        ∃ a b d, a < b ∧ b < gap ∧ gap ≤ d ∧ d < n ∧
          p.read b < p.read d ∧ p.read d < p.read a := by
  have hm : ∀ i, i < n → p.read i < n := by
    intro i hi
    simp [Permutation.read, hi]
  have hread : (insertPermutation p gap hg).read = insert p.read gap n :=
    funext (insertPermutation_read p gap hg)
  rw [hread]
  exact insert_max_3142_iff hg hm

theorem insertPermutation_has2143_iff {n : Nat} (p : Permutation n) (gap : Nat)
    (hg : gap ≤ n) :
    Has2143 (n + 1) (insertPermutation p gap hg).read ↔
      Has2143 n p.read ∨
        ∃ a b d, a < b ∧ b < gap ∧ gap ≤ d ∧ d < n ∧
          p.read b < p.read a ∧ p.read a < p.read d := by
  have hm : ∀ i, i < n → p.read i < n := by
    intro i hi
    simp [Permutation.read, hi]
  have hread : (insertPermutation p gap hg).read = insert p.read gap n :=
    funext (insertPermutation_read p gap hg)
  rw [hread]
  exact insert_max_2143_iff hg hm

theorem insertPermutation_has246135_iff {n : Nat} (p : Permutation n) (gap : Nat)
    (hg : gap ≤ n) :
    Has246135 (n + 1) (insertPermutation p gap hg).read ↔
      Has246135 n p.read ∨
        ∃ a b d e fpos, a < b ∧ b < gap ∧ gap ≤ d ∧ d < e ∧ e < fpos ∧ fpos < n ∧
          p.read d < p.read a ∧ p.read a < p.read e ∧
            p.read e < p.read b ∧ p.read b < p.read fpos := by
  have hm : ∀ i, i < n → p.read i < n := by
    intro i hi
    simp [Permutation.read, hi]
  have hread : (insertPermutation p gap hg).read = insert p.read gap n :=
    funext (insertPermutation_read p gap hg)
  rw [hread]
  exact insert_max_246135_iff hg hm

theorem insertPermutation_has2413_iff {n : Nat} (p : Permutation n) (gap : Nat)
    (hg : gap ≤ n) :
    Has2413 (n + 1) (insertPermutation p gap hg).read ↔
      Has2413 n p.read ∨
        ∃ a c d, a < gap ∧ gap ≤ c ∧ c < d ∧ d < n ∧
          p.read c < p.read a ∧ p.read a < p.read d := by
  have hm : ∀ i, i < n → p.read i < n := by
    intro i hi
    simp [Permutation.read, hi]
  have hread : (insertPermutation p gap hg).read = insert p.read gap n :=
    funext (insertPermutation_read p gap hg)
  rw [hread]
  exact insert_max_2413_iff hg hm

theorem insertPermutation_avoids3142_iff {n : Nat} (p : Permutation n) (gap : Nat)
    (hg : gap ≤ n) :
    Avoids (insertPermutation p gap hg) [3, 1, 4, 2] ↔
      Avoids p [3, 1, 4, 2] ∧
        ¬ ∃ a b d, a < b ∧ b < gap ∧ gap ≤ d ∧ d < n ∧
          p.read b < p.read d ∧ p.read d < p.read a := by
  change ¬ Contains (n + 1) (insertPermutation p gap hg).read [3, 1, 4, 2] ↔
    ¬ Contains n p.read [3, 1, 4, 2] ∧ _
  rw [contains3142_iff, contains3142_iff, insertPermutation_has3142_iff p gap hg]
  simp

theorem insertPermutation_avoids2143_iff {n : Nat} (p : Permutation n) (gap : Nat)
    (hg : gap ≤ n) :
    Avoids (insertPermutation p gap hg) [2, 1, 4, 3] ↔
      Avoids p [2, 1, 4, 3] ∧
        ¬ ∃ a b d, a < b ∧ b < gap ∧ gap ≤ d ∧ d < n ∧
          p.read b < p.read a ∧ p.read a < p.read d := by
  change ¬ Contains (n + 1) (insertPermutation p gap hg).read [2, 1, 4, 3] ↔
    ¬ Contains n p.read [2, 1, 4, 3] ∧ _
  rw [contains2143_iff, contains2143_iff, insertPermutation_has2143_iff p gap hg]
  simp

theorem insertPermutation_avoids246135_iff {n : Nat} (p : Permutation n) (gap : Nat)
    (hg : gap ≤ n) :
    Avoids (insertPermutation p gap hg) [2, 4, 6, 1, 3, 5] ↔
      Avoids p [2, 4, 6, 1, 3, 5] ∧
        ¬ ∃ a b d e fpos, a < b ∧ b < gap ∧ gap ≤ d ∧ d < e ∧ e < fpos ∧ fpos < n ∧
          p.read d < p.read a ∧ p.read a < p.read e ∧
            p.read e < p.read b ∧ p.read b < p.read fpos := by
  change ¬ Contains (n + 1) (insertPermutation p gap hg).read [2, 4, 6, 1, 3, 5] ↔
    ¬ Contains n p.read [2, 4, 6, 1, 3, 5] ∧ _
  rw [contains246135_iff, contains246135_iff,
    insertPermutation_has246135_iff p gap hg]
  simp

theorem insertPermutation_avoidsA_iff {n : Nat} (p : Permutation n) (gap : Nat)
    (hg : gap ≤ n) :
    (Avoids (insertPermutation p gap hg) [2, 1, 4, 3] ∧
      Avoids (insertPermutation p gap hg) [2, 4, 6, 1, 3, 5]) ↔
      (Avoids p [2, 1, 4, 3] ∧ Avoids p [2, 4, 6, 1, 3, 5] ∧
        (¬ ∃ a b d, a < b ∧ b < gap ∧ gap ≤ d ∧ d < n ∧
          p.read b < p.read a ∧ p.read a < p.read d) ∧
        (¬ ∃ a b d e fpos, a < b ∧ b < gap ∧ gap ≤ d ∧ d < e ∧
          e < fpos ∧ fpos < n ∧ p.read d < p.read a ∧ p.read a < p.read e ∧
          p.read e < p.read b ∧ p.read b < p.read fpos)) := by
  constructor
  · rintro ⟨h2143, h246135⟩
    rcases (insertPermutation_avoids2143_iff p gap hg).mp h2143 with ⟨ha, hno2143⟩
    rcases (insertPermutation_avoids246135_iff p gap hg).mp h246135 with ⟨hb, hno246135⟩
    exact ⟨ha, hb, hno2143, hno246135⟩
  · rintro ⟨ha, hb, hno2143, hno246135⟩
    exact ⟨(insertPermutation_avoids2143_iff p gap hg).mpr ⟨ha, hno2143⟩,
      (insertPermutation_avoids246135_iff p gap hg).mpr ⟨hb, hno246135⟩⟩

theorem insertPermutation_avoidsB_iff {n : Nat} (p : Permutation n) (gap : Nat)
    (hg : gap ≤ n) :
    Avoids (insertPermutation p gap hg) [2, 4, 1, 3] ↔
      Avoids p [2, 4, 1, 3] ∧
        ¬ ∃ a c d, a < gap ∧ gap ≤ c ∧ c < d ∧ d < n ∧
          p.read c < p.read a ∧ p.read a < p.read d := by
  change ¬ Contains (n + 1) (insertPermutation p gap hg).read [2, 4, 1, 3] ↔
    ¬ Contains n p.read [2, 4, 1, 3] ∧ _
  rw [contains2413_iff, contains2413_iff,
    insertPermutation_has2413_iff p gap hg]
  simp

theorem bottom_cut_permutation_iff_skew_cut {n gap : Nat} (p : Permutation n)
    (hg : gap ≤ n)
    (right_below_first : ∀ d, gap ≤ d → d < n → p.read d < p.read 0)
    (avoid : Avoids p [3, 1, 4, 2]) :
    Avoids (insertPermutation p gap hg) [3, 1, 4, 2] ↔ SkewCut n p.read gap := by
  have hm : ∀ i, i < n → p.read i < n := by
    intro i hi
    simp [Permutation.read, hi]
  have distinct : ∀ i j, i < j → j < n → p.read i ≠ p.read j := by
    intro i j hij hj heq
    have hi : i < n := by omega
    have hvals : p.values ⟨i, hi⟩ = p.values ⟨j, hj⟩ := by
      apply Fin.ext
      simpa [Permutation.read, hi, hj] using heq
    have hinv := congrArg p.inverse hvals
    have hidx : (⟨i, hi⟩ : Fin n) = ⟨j, hj⟩ := by
      calc
        (⟨i, hi⟩ : Fin n) = p.inverse (p.values ⟨i, hi⟩) := (p.inverse_values _).symm
        _ = p.inverse (p.values ⟨j, hj⟩) := hinv
        _ = ⟨j, hj⟩ := p.inverse_values _
    have hijEq : i = j := by simpa using congrArg Fin.val hidx
    omega
  have hread : (insertPermutation p gap hg).read = insert p.read gap n :=
    funext (insertPermutation_read p gap hg)
  change ¬ Contains (n + 1) (insertPermutation p gap hg).read [3, 1, 4, 2] ↔
    SkewCut n p.read gap
  rw [hread]
  exact bottom_cut_iff_skew_cut hg hm distinct right_below_first avoid


end Wilf

end

/- FormalTarget.lean -/
section

/-!
Existence statements for the two refinements. Some declaration names
come from an earlier approach. The propositions specify only inverse
and statistic laws. The witnesses in Bijections.lean use finite ranks.
-/

namespace Wilf

def insertRead {n : Nat} (p : Permutation n) (gap : Fin (n + 1)) (i : Nat) : Nat :=
  if i < gap.val then p.read i else if i = gap.val then n else p.read (i - 1)

noncomputable def ActiveA {n : Nat} (p : A n) : List (Fin (n + 1)) := by
  classical
  exact (List.ofFn (fun gap : Fin (n + 1) => gap)).filter fun gap => decide (
      ¬ Contains (n + 1) (insertRead p.1 gap) [2, 1, 4, 3] ∧
      ¬ Contains (n + 1) (insertRead p.1 gap) [2, 4, 6, 1, 3, 5])

noncomputable def ActiveB {n : Nat} (p : B n) : List (Fin (n + 1)) := by
  classical
  exact (List.ofFn (fun gap : Fin (n + 1) => gap)).filter fun gap =>
    decide (¬ Contains (n + 1) (insertRead p.1 gap) [2, 4, 1, 3])

def inverseDescents {n : Nat} (p : Permutation n) : List (Fin n) :=
  (List.ofFn (fun i : Fin n => i)).filter fun i => decide (
    if h : i.val + 1 < n then
      (p.inverse ⟨i.val + 1, h⟩).val < (p.inverse i).val
    else False)

def inverseLeftToRightMinima {n : Nat} (p : Permutation n) : List (Fin n) :=
  (List.ofFn (fun i : Fin n => i)).filter fun i => decide (
    ∀ j : Fin n, j.val < i.val → (p.inverse i).val < (p.inverse j).val)

def IsSkewCut {n : Nat} (p : Permutation n) (k : Nat) : Prop :=
  0 < k ∧ k < n ∧
    ∀ i j, i < k → k ≤ j → j < n → p.read j < p.read i

noncomputable def skewComponentCount {n : Nat} (p : Permutation n) : Nat := by
  classical
  exact if hn : n = 0 then 0 else
    1 + ((List.ofFn (fun k : Fin n => k)).filter fun k => decide (IsSkewCut p k.val)).length

abbrev A0 (n : Nat) := {p : A n // ¬ Contains n p.1.read [3, 1, 4, 2]}
abbrev B0 (n : Nat) := {p : B n // ¬ Contains n p.1.read [3, 1, 4, 2]}

/-- Joint preservation of the active count and both sets of inverse
positions. Active sites include the zero gap. -/
def TreeRefinement (n : Nat) : Prop :=
  ∃ (forward : A n → B n) (backward : B n → A n),
    (∀ p, backward (forward p) = p) ∧
    (∀ q, forward (backward q) = q) ∧
    (∀ p : A n,
      (ActiveA p).length = (ActiveB (forward p)).length ∧
      inverseDescents p.1 = inverseDescents (forward p).1 ∧
      inverseLeftToRightMinima p.1 = inverseLeftToRightMinima (forward p).1)

/-- A bijection of the restricted classes preserving component counts. -/
def RestrictedForestBijection (n : Nat) : Prop :=
  ∃ (forward : A0 n → B0 n) (backward : B0 n → A0 n),
    (∀ p, backward (forward p) = p) ∧
    (∀ q, forward (backward q) = q) ∧
    (∀ p : A0 n,
      skewComponentCount p.1.1 = skewComponentCount (forward p).1.1)

/-- A bijection of the full classes respecting the extra avoidance
condition and agreeing on the restricted subset with a component-preserving map. -/
def AvoidanceExtension (n : Nat) : Prop :=
  ∃ (g : A0 n → B0 n) (gInv : B0 n → A0 n)
    (F : A n → B n) (FInv : B n → A n),
    (∀ p, gInv (g p) = p) ∧ (∀ q, g (gInv q) = q) ∧
    (∀ p, FInv (F p) = p) ∧ (∀ q, F (FInv q) = q) ∧
    (∀ p : A0 n, (F p.1).1 = (g p).1.1) ∧
    (∀ p : A n,
      (¬ Contains n p.1.read [3, 1, 4, 2]) ↔
      (¬ Contains n (F p).1.read [3, 1, 4, 2])) ∧
    (∀ p : A0 n,
      skewComponentCount p.1.1 = skewComponentCount (g p).1.1)

/-- The active-site refinement and the separate avoidance extension,
including an explicit restriction to the smaller classes. -/
def BaselinePublicationTheorems (n : Nat) : Prop :=
  TreeRefinement n ∧ RestrictedForestBijection n ∧ AvoidanceExtension n


end Wilf

end

/- InsertionStats.lean -/
section

namespace Wilf

/-- The position of a value in a permutation. -/
def position {n : Nat} (p : Permutation n) (v : Fin n) : Nat :=
  (p.inverse v).val

/-- The inverse-descent bit at adjacent values `i` and `i+1`. -/
def inverseDescentAt {n : Nat} (p : Permutation n) (i : Nat) (hi : i + 1 < n) : Bool :=
  decide (position p ⟨i + 1, hi⟩ < position p ⟨i, by omega⟩)

def inverseDescentBitBool {n : Nat} (p : Permutation n) (i : Nat) : Bool :=
  if h : i + 1 < n then inverseDescentAt p i h else false

def inverseDescentCount {n : Nat} (p : Permutation n) : Nat :=
  (List.range (n - 1)).countP (inverseDescentBitBool p)

def inverseLeftRecordAt {n : Nat} (p : Permutation n) (i : Nat) (hi : i < n) : Bool :=
  decide (∀ j : Fin i, position p ⟨i, hi⟩ <
    position p ⟨j.val, Nat.lt_trans j.isLt hi⟩)

def inverseLeftRecordBitBool {n : Nat} (p : Permutation n) (i : Nat) : Bool :=
  if h : i < n then inverseLeftRecordAt p i h else false

def inverseLeftRecordCount {n : Nat} (p : Permutation n) : Nat :=
  (List.range n).countP (inverseLeftRecordBitBool p)

inductive MainMoveLetter where
  | a | b
  deriving DecidableEq, BEq, Repr

structure MainMoveCode where
  letter : MainMoveLetter
  reset : Bool
  deriving DecidableEq, Repr

def mainMoveCode {n : Nat} (p : Permutation n) (gap : Nat) (hn : 0 < n) : MainMoveCode :=
  { letter := if gap ≤ position p ⟨n - 1, by omega⟩ then .b else .a
    reset := decide (gap = 0) }

/-- Existing adjacent-value inverse descents are preserved by inserting a new
maximum: both positions move through the same strictly increasing shift. -/
theorem insertPermutation_inverseDescentAt_old {n : Nat} (p : Permutation n)
    (gap : Nat) (hg : gap ≤ n) (i : Nat) (hi : i + 1 < n) :
    inverseDescentAt (insertPermutation p gap hg) i (by omega) =
      inverseDescentAt p i hi := by
  unfold inverseDescentAt position
  simp only [insertPermutation, insertPermutationInverse,
    dif_neg (by omega : i ≠ n), dif_neg (by omega : i + 1 ≠ n)]
  apply decide_eq_decide.mpr
  exact shifted_lt_iff (gap := gap) (i := (p.inverse ⟨i + 1, hi⟩).val)
    (j := (p.inverse ⟨i, by omega⟩).val)

/-- The new top inverse-descent bit records whether the old maximum lies at or
to the right of the insertion gap. -/
theorem insertPermutation_inverseDescentAt_top {n : Nat} (p : Permutation n)
    (gap i : Nat) (hg : gap ≤ n) (hi : i + 1 = n) :
    inverseDescentAt (insertPermutation p gap hg) i (by omega) =
      decide (gap ≤ position p ⟨i, by omega⟩) := by
  unfold inverseDescentAt position
  change decide ((insertPermutationInverse p gap hg ⟨i + 1, by omega⟩).val <
      (insertPermutationInverse p gap hg ⟨i, by omega⟩).val) = _
  simp only [insertPermutationInverse, dif_pos hi, dif_neg (by omega : i ≠ n)]
  apply decide_eq_decide.mpr
  exact gap_lt_shifted_iff (gap := gap) (i := (p.inverse ⟨i, by omega⟩).val)

/-- The aggregate inverse-descent count gains exactly one when the old maximum
was at or to the right of the insertion gap. -/
theorem insertPermutation_inverseDescentCount {n : Nat} (p : Permutation n)
    (gap : Nat) (hg : gap ≤ n) (hn : 0 < n) :
    inverseDescentCount (insertPermutation p gap hg) =
      inverseDescentCount p +
        (if gap ≤ position p ⟨n - 1, by omega⟩ then 1 else 0) := by
  have hsub : n - 1 + 1 = n := by omega
  have hcongr : List.countP (inverseDescentBitBool (insertPermutation p gap hg))
      (List.range (n - 1)) = List.countP (inverseDescentBitBool p) (List.range (n - 1)) := by
    apply List.countP_congr
    intro i hi
    have hin : i < n - 1 := (List.mem_range.mp hi)
    have hv : i + 1 < n := by omega
    have hvnew : i + 1 < n + 1 := by omega
    have heq := insertPermutation_inverseDescentAt_old p gap hg i hv
    simpa [inverseDescentBitBool, hv, hvnew] using heq
  unfold inverseDescentCount
  have hnew : (n + 1) - 1 = n := by omega
  have hrange : List.range n = List.range (n - 1) ++ [n - 1] := by
    calc
      List.range n = List.range (n - 1 + 1) := congrArg List.range hsub.symm
      _ = List.range (n - 1) ++ [n - 1] := List.range_succ
  rw [hnew, hrange, List.countP_append, hcongr]
  simp only [List.countP_cons, List.countP_nil]
  have htop := insertPermutation_inverseDescentAt_top p gap (n - 1) hg (by omega)
  simp [inverseDescentBitBool, htop, show n - 1 < n by omega]

/-- The relative order of positions of two old values is unchanged. -/
theorem insertPermutation_oldPosition_lt_iff {n : Nat} (p : Permutation n)
    (gap : Nat) (hg : gap ≤ n) (i j : Nat) (hi : i < n) (hj : j < n) :
    position (insertPermutation p gap hg) ⟨i, by omega⟩ <
        position (insertPermutation p gap hg) ⟨j, by omega⟩ ↔
      position p ⟨i, hi⟩ < position p ⟨j, hj⟩ := by
  unfold position
  simp only [insertPermutation, insertPermutationInverse,
    dif_neg (by omega : i ≠ n), dif_neg (by omega : j ≠ n)]
  exact shifted_lt_iff

theorem insertPermutation_gap_lt_oldPosition_iff {n : Nat} (p : Permutation n)
    (gap : Nat) (hg : gap ≤ n) (j : Nat) (hj : j < n) :
    gap < position (insertPermutation p gap hg) ⟨j, by omega⟩ ↔
      gap ≤ position p ⟨j, hj⟩ := by
  unfold position
  simp only [insertPermutation, insertPermutationInverse, dif_neg (by omega : j ≠ n)]
  exact gap_lt_shifted_iff

theorem insertPermutation_position_newMax {n : Nat} (p : Permutation n)
    (gap : Nat) (hg : gap ≤ n) :
    position (insertPermutation p gap hg) ⟨n, by omega⟩ = gap := by
  simp [position, insertPermutation, insertPermutationInverse]

/-- Inserting a new maximum does not change whether any old value is a
left-to-right minimum in the inverse permutation. -/
theorem insertPermutation_inverseLeftRecordAt_old {n : Nat} (p : Permutation n)
    (gap i : Nat) (hg : gap ≤ n) (hi : i < n) :
    inverseLeftRecordAt (insertPermutation p gap hg) i (by omega) =
      inverseLeftRecordAt p i hi := by
  unfold inverseLeftRecordAt
  apply decide_eq_decide.mpr
  constructor
  · intro h j
    exact (insertPermutation_oldPosition_lt_iff p gap hg i j.val hi
      (Nat.lt_trans j.isLt hi)).mp (h j)
  · intro h j
    exact (insertPermutation_oldPosition_lt_iff p gap hg i j.val hi
      (Nat.lt_trans j.isLt hi)).mpr (h j)

/-- The new maximum is an inverse left-to-right minimum exactly when it is
inserted at the first gap. -/
theorem insertPermutation_inverseLeftRecordAt_top {n : Nat} (p : Permutation n)
    (gap : Nat) (hg : gap ≤ n) (hn : 0 < n) :
    inverseLeftRecordAt (insertPermutation p gap hg) n (by omega) = decide (gap = 0) := by
  unfold inverseLeftRecordAt
  apply decide_eq_decide.mpr
  constructor
  · intro h
    cases gap with
    | zero => rfl
    | succ k =>
      let v := p.values ⟨0, hn⟩
      have hv : v.val < n := v.isLt
      have hpos : position p v = 0 := congrArg Fin.val (p.inverse_values ⟨0, hn⟩)
      have hrec := h ⟨v.val, hv⟩
      rw [insertPermutation_position_newMax] at hrec
      have hle := (insertPermutation_gap_lt_oldPosition_iff p (k + 1) hg v.val hv).mp hrec
      simp [hpos] at hle
  · intro hgap
    subst gap
    intro j
    rw [insertPermutation_position_newMax]
    apply (insertPermutation_gap_lt_oldPosition_iff p 0 hg j.val j.isLt).mpr
    exact Nat.zero_le _

/-- The inverse left-record count increases exactly for insertion at gap zero. -/
theorem insertPermutation_inverseLeftRecordCount {n : Nat} (p : Permutation n)
    (gap : Nat) (hg : gap ≤ n) (hn : 0 < n) :
    inverseLeftRecordCount (insertPermutation p gap hg) =
      inverseLeftRecordCount p + (if gap = 0 then 1 else 0) := by
  have hcongr : List.countP (inverseLeftRecordBitBool (insertPermutation p gap hg))
      (List.range n) = List.countP (inverseLeftRecordBitBool p) (List.range n) := by
    apply List.countP_congr
    intro i hi
    have hin : i < n := List.mem_range.mp hi
    have hinNew : i < n + 1 := by omega
    have heq := insertPermutation_inverseLeftRecordAt_old p gap i hg hin
    simpa [inverseLeftRecordBitBool, hin, hinNew] using heq
  unfold inverseLeftRecordCount
  rw [List.range_succ, List.countP_append, hcongr]
  simp only [List.countP_cons, List.countP_nil]
  have htop := insertPermutation_inverseLeftRecordAt_top p gap hg hn
  simp [inverseLeftRecordBitBool, htop]

/-- The first insertion has no adjacent-value inverse descent and creates the
first inverse left-to-right record. -/
theorem insertPermutation_inverseStats_empty {p : Permutation 0} (gap : Nat)
    (hg : gap ≤ 0) :
    inverseDescentCount (insertPermutation p gap hg) = 0 ∧
      inverseLeftRecordCount (insertPermutation p gap hg) = 1 := by
  have hgap : gap = 0 := by omega
  subst gap
  constructor
  · simp [inverseDescentCount]
  · simp [inverseLeftRecordCount, inverseLeftRecordBitBool,
      inverseLeftRecordAt, position, insertPermutation, insertPermutationInverse]

/-- The paper's `b` and reset bits read off the two local inverse-statistic
increments for every move after the initial insertion. -/
theorem mainMoveCode_realizes_statistics {n : Nat} (p : Permutation n)
    (gap : Nat) (hg : gap ≤ n) (hn : 0 < n) :
    inverseDescentCount (insertPermutation p gap hg) = inverseDescentCount p +
        (if (mainMoveCode p gap hn).letter = .b then 1 else 0) ∧
      inverseLeftRecordCount (insertPermutation p gap hg) = inverseLeftRecordCount p +
        (if (mainMoveCode p gap hn).reset then 1 else 0) := by
  constructor
  · simpa [mainMoveCode, MainMoveLetter] using insertPermutation_inverseDescentCount p gap hg hn
  · simpa [mainMoveCode, MainMoveLetter] using insertPermutation_inverseLeftRecordCount p gap hg hn


end Wilf

end

/- GapListBridge.lean -/
section

namespace History.Geo

theorem pair_iff_positions {a b : Nat} {xs : Seq} :
    Pair a b xs ↔ ∃ i j : Nat, i < j ∧ xs[i]? = some a ∧ xs[j]? = some b := by
  induction xs with
  | nil => simp [Pair]
  | cons x xs ih =>
    constructor
    · intro hp
      rcases pair_cons.mp hp with h | h
      · rcases h with ⟨rfl, hb⟩
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hb
        refine ⟨0, j+1, by omega, ?_, ?_⟩ <;> simp [hj]
      · obtain ⟨i, j, hij, ha, hb⟩ := ih.mp h
        exact ⟨i+1, j+1, by omega, by simpa using ha, by simpa using hb⟩
    · rintro ⟨i, j, hij, ha, hb⟩
      by_cases hi : i = 0
      · subst i
        have hjpos : 0 < j := by omega
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        have hxa : x = a := by simpa using ha
        have hb' : xs[j']? = some b := by simpa using hb
        have hmem : b ∈ xs := (List.mem_iff_getElem?).mpr ⟨j', hb'⟩
        exact pair_cons.mpr (Or.inl ⟨hxa.symm, hmem⟩)
      · have hiPos : 0 < i := Nat.pos_of_ne_zero hi
        obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        have hij' : i' < j' := by omega
        have ha' : xs[i']? = some a := by simpa using ha
        have hb' : xs[j']? = some b := by simpa using hb
        exact pair_cons.mpr (Or.inr (ih.mpr ⟨i', j', hij', ha', hb'⟩))

theorem triple_iff_positions {a b c : Nat} {xs : Seq} :
    Triple a b c xs ↔ ∃ i j k : Nat, i < j ∧ j < k ∧
      xs[i]? = some a ∧ xs[j]? = some b ∧ xs[k]? = some c := by
  induction xs with
  | nil => simp [Triple]
  | cons x xs ih =>
    constructor
    · intro hp
      rcases triple_cons.mp hp with h | h
      · rcases h with ⟨rfl, hpair⟩
        obtain ⟨i,j,hi,hb,hc⟩ :=
          (pair_iff_positions (a := b) (b := c) (xs := xs)).mp hpair
        refine ⟨0,i+1,j+1,by omega,by omega,?_,?_,?_⟩ <;> simp [hb,hc]
      · obtain ⟨i,j,k,hij,hjk,ha,hb,hc⟩ := ih.mp h
        exact ⟨i+1,j+1,k+1,by omega,by omega,by simpa using ha,
          by simpa using hb,by simpa using hc⟩
    · rintro ⟨i,j,k,hij,hjk,ha,hb,hc⟩
      by_cases hi : i = 0
      · subst i
        obtain ⟨j',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        obtain ⟨k',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hxa : x = a := by simpa using ha
        have hb' : xs[j']? = some b := by simpa using hb
        have hc' : xs[k']? = some c := by simpa using hc
        exact triple_cons.mpr (Or.inl ⟨hxa.symm,
          pair_iff_positions.mpr ⟨j',k',by omega,hb',hc'⟩⟩)
      · obtain ⟨i',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        obtain ⟨j',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        obtain ⟨k',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have ha' : xs[i']? = some a := by simpa using ha
        have hb' : xs[j']? = some b := by simpa using hb
        have hc' : xs[k']? = some c := by simpa using hc
        exact triple_cons.mpr (Or.inr (ih.mpr ⟨i',j',k',by omega,by omega,ha',hb',hc'⟩))

theorem pair_take_iff {a b : Nat} {xs : Seq} {gap : Nat} :
    Pair a b (xs.take gap) ↔ ∃ i j : Nat, i < j ∧ j < gap ∧
      xs[i]? = some a ∧ xs[j]? = some b := by
  rw [pair_iff_positions]
  constructor
  · rintro ⟨i,j,hij,ha,hb⟩
    have hi : i < gap := by
      by_cases h : i < gap
      · exact h
      · rw [List.getElem?_take] at ha
        simp [h] at ha
    have hj : j < gap := by
      by_cases h : j < gap
      · exact h
      · rw [List.getElem?_take] at hb
        simp [h] at hb
    have ha' : xs[i]? = some a := by simpa [List.getElem?_take, hi] using ha
    have hb' : xs[j]? = some b := by simpa [List.getElem?_take, hj] using hb
    exact ⟨i,j,hij,hj,ha',hb'⟩
  · rintro ⟨i,j,hij,hjg,ha,hb⟩
    have hi : i < gap := by omega
    refine ⟨i,j,hij,?_,?_⟩
    · rw [List.getElem?_take]; simp [hi,ha]
    · rw [List.getElem?_take]; simp [hjg,hb]

theorem pair_drop_iff {a b : Nat} {xs : Seq} {gap : Nat} :
    Pair a b (xs.drop gap) ↔ ∃ i j : Nat, gap ≤ i ∧ i < j ∧ j < xs.length ∧
      xs[i]? = some a ∧ xs[j]? = some b := by
  rw [pair_iff_positions]
  simp only [List.getElem?_drop]
  constructor
  · rintro ⟨i,j,hij,ha,hb⟩
    rcases List.getElem?_eq_some_iff.mp ha with ⟨hi,_⟩
    rcases List.getElem?_eq_some_iff.mp hb with ⟨hj,_⟩
    exact ⟨gap+i,gap+j,by omega,by omega,hj,ha,hb⟩
  · rintro ⟨i,j,hgi,hij,hj,ha,hb⟩
    refine ⟨i-gap,j-gap,by omega,?_,?_⟩
    · rw [show gap + (i-gap) = i by omega]
      exact ha
    · rw [show gap + (j-gap) = j by omega]
      exact hb

theorem mem_take_iff {a : Nat} {xs : Seq} {gap : Nat} :
    a ∈ xs.take gap ↔ ∃ i : Nat, i < gap ∧ xs[i]? = some a := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨i,hi⟩
    by_cases h : i < gap
    · exact ⟨i,h,by simpa [List.getElem?_take,h] using hi⟩
    · rw [List.getElem?_take, if_neg h] at hi
      simp at hi
  · rintro ⟨i,hi,hval⟩
    exact ⟨i,by simp [hi,hval]⟩

theorem mem_drop_iff {a : Nat} {xs : Seq} {gap : Nat} :
    a ∈ xs.drop gap ↔ ∃ i : Nat, gap ≤ i ∧ i < xs.length ∧ xs[i]? = some a := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨i,hi⟩
    have hb : gap+i < xs.length := (List.getElem?_eq_some_iff.mp (by simpa using hi)).choose
    exact ⟨gap+i,by omega,hb,by simpa using hi⟩
  · rintro ⟨i,hgi,hi,hval⟩
    refine ⟨i-gap,?_⟩
    rw [List.getElem?_drop, show gap+(i-gap)=i by omega]
    exact hval

theorem triple_take_iff {a b c : Nat} {xs : Seq} {gap : Nat} :
    Triple a b c (xs.take gap) ↔ ∃ i j k : Nat, i < j ∧ j < k ∧ k < gap ∧
      xs[i]? = some a ∧ xs[j]? = some b ∧ xs[k]? = some c := by
  rw [triple_iff_positions]
  constructor
  · rintro ⟨i,j,k,hij,hjk,ha,hb,hc⟩
    have hkg : k < gap := by
      by_cases h : k < gap
      · exact h
      · rw [List.getElem?_take] at hc
        simp [h] at hc
    have hi : i < gap := Nat.lt_trans hij (Nat.lt_trans hjk hkg)
    have hj : j < gap := Nat.lt_trans hjk hkg
    have hk : k < gap := by omega
    have ha' : xs[i]? = some a := by simpa [List.getElem?_take,hi] using ha
    have hb' : xs[j]? = some b := by simpa [List.getElem?_take,hj] using hb
    have hc' : xs[k]? = some c := by simpa [List.getElem?_take,hk] using hc
    exact ⟨i,j,k,hij,hjk,hk,ha',hb',hc'⟩
  · rintro ⟨i,j,k,hij,hjk,hkg,ha,hb,hc⟩
    have hi : i < gap := by omega
    have hj : j < gap := by omega
    exact ⟨i,j,k,hij,hjk,by simp [hi,ha],
      by simp [hj,hb],by simp [hkg,hc]⟩

theorem triple_drop_iff {a b c : Nat} {xs : Seq} {gap : Nat} :
    Triple a b c (xs.drop gap) ↔ ∃ i j k : Nat, gap ≤ i ∧ i < j ∧ j < k ∧ k < xs.length ∧
      xs[i]? = some a ∧ xs[j]? = some b ∧ xs[k]? = some c := by
  rw [triple_iff_positions]
  constructor
  · rintro ⟨i,j,k,hij,hjk,ha,hb,hc⟩
    simp only [List.getElem?_drop] at ha hb hc
    rcases List.getElem?_eq_some_iff.mp ha with ⟨hi,_⟩
    rcases List.getElem?_eq_some_iff.mp hb with ⟨hj,_⟩
    rcases List.getElem?_eq_some_iff.mp hc with ⟨hk,_⟩
    exact ⟨gap+i,gap+j,gap+k,by omega,by omega,by omega,hk,ha,hb,hc⟩
  · rintro ⟨i,j,k,hgi,hij,hjk,hk,ha,hb,hc⟩
    refine ⟨i-gap,j-gap,k-gap,by omega,by omega,?_,?_,?_⟩
    · rw [List.getElem?_drop, show gap+(i-gap)=i by omega]; exact ha
    · rw [List.getElem?_drop, show gap+(j-gap)=j by omega]; exact hb
    · rw [List.getElem?_drop, show gap+(k-gap)=k by omega]; exact hc

def GapWitness2143 (xs : Seq) (gap : Nat) : Prop :=
  ∃ i j d a b c, i < j ∧ j < gap ∧ gap ≤ d ∧ d < xs.length ∧
    xs[i]? = some a ∧ xs[j]? = some b ∧ xs[d]? = some c ∧ b < a ∧ a < c

def GapWitness246135 (xs : Seq) (gap : Nat) : Prop :=
  ∃ i j k l m a b c d e, i < j ∧ j < gap ∧ gap ≤ k ∧ k < l ∧ l < m ∧ m < xs.length ∧
    xs[i]? = some a ∧ xs[j]? = some b ∧ xs[k]? = some c ∧
    xs[l]? = some d ∧ xs[m]? = some e ∧ c < a ∧ a < d ∧ d < b ∧ b < e

def GapWitness2413 (xs : Seq) (gap : Nat) : Prop :=
  ∃ i j k a b c, i < gap ∧ gap ≤ j ∧ j < k ∧ k < xs.length ∧
    xs[i]? = some a ∧ xs[j]? = some b ∧ xs[k]? = some c ∧ b < a ∧ a < c

def GapWitness3142 (xs : Seq) (gap : Nat) : Prop :=
  ∃ i j d a b c, i < j ∧ j < gap ∧ gap ≤ d ∧ d < xs.length ∧
    xs[i]? = some a ∧ xs[j]? = some b ∧ xs[d]? = some c ∧ b < c ∧ c < a

theorem not_ok2143_take_drop (xs : Seq) (gap : Nat) :
    ¬ Ok2143 (xs.take gap) (xs.drop gap) ↔ GapWitness2143 xs gap := by
  classical
  constructor
  · intro h
    have he : ∃ a b c, Pair a b (xs.take gap) ∧ c ∈ xs.drop gap ∧ b < a ∧ a < c := by
      by_cases hn : ∃ a b c, Pair a b (xs.take gap) ∧ c ∈ xs.drop gap ∧ b < a ∧ a < c
      · exact hn
      · have hok : Ok2143 (xs.take gap) (xs.drop gap) := by
          intro a b c hp hc hba hac
          exact hn ⟨a,b,c,hp,hc,hba,hac⟩
        exact False.elim (h hok)
    rcases he with ⟨a,b,c,hp,hc,hba,hac⟩
    rcases (pair_take_iff (xs := xs) (gap := gap)).mp hp with ⟨i,j,hij,hjg,hi,hj⟩
    rcases (mem_drop_iff (xs := xs) (gap := gap)).mp hc with ⟨d,hgd,hd,hc⟩
    exact ⟨i,j,d,a,b,c,hij,hjg,hgd,hd,hi,hj,hc,hba,hac⟩
  · rintro ⟨i,j,d,a,b,c,hij,hjg,hgd,hd,hi,hj,hc,hba,hac⟩ hok
    exact hok
      ((pair_take_iff (xs := xs) (gap := gap)).mpr ⟨i,j,hij,hjg,hi,hj⟩)
      ((mem_drop_iff (xs := xs) (gap := gap)).mpr ⟨d,hgd,hd,hc⟩) hba hac

theorem not_ok246135_take_drop (xs : Seq) (gap : Nat) :
    ¬ Ok246135 (xs.take gap) (xs.drop gap) ↔ GapWitness246135 xs gap := by
  classical
  constructor
  · intro h
    have he : ∃ a b c d e, Pair a b (xs.take gap) ∧ Triple c d e (xs.drop gap) ∧
        c < a ∧ a < d ∧ d < b ∧ b < e := by
      by_cases hn : ∃ a b c d e, Pair a b (xs.take gap) ∧ Triple c d e (xs.drop gap) ∧
          c < a ∧ a < d ∧ d < b ∧ b < e
      · exact hn
      · have hok : Ok246135 (xs.take gap) (xs.drop gap) := by
          intro a b c d e hp ht hca had hdb hbe
          exact hn ⟨a,b,c,d,e,hp,ht,hca,had,hdb,hbe⟩
        exact False.elim (h hok)
    rcases he with ⟨a,b,c,d,e,hp,ht,hca,had,hdb,hbe⟩
    rcases (pair_take_iff (xs := xs) (gap := gap)).mp hp with ⟨i,j,hij,hjg,hi,hj⟩
    rcases (triple_drop_iff (xs := xs) (gap := gap)).mp ht with
      ⟨k,l,m,hgk,hkl,hlm,hm,hc,hd,he⟩
    exact ⟨i,j,k,l,m,a,b,c,d,e,hij,hjg,hgk,hkl,hlm,hm,hi,hj,hc,hd,he,hca,had,hdb,hbe⟩
  · rintro ⟨i,j,k,l,m,a,b,c,d,e,hij,hjg,hgk,hkl,hlm,hm,hi,hj,hc,hd,he,hca,had,hdb,hbe⟩ hok
    exact hok
      ((pair_take_iff (xs := xs) (gap := gap)).mpr ⟨i,j,hij,hjg,hi,hj⟩)
      ((triple_drop_iff (xs := xs) (gap := gap)).mpr ⟨k,l,m,hgk,hkl,hlm,hm,hc,hd,he⟩)
      hca had hdb hbe

theorem not_ok2413_take_drop (xs : Seq) (gap : Nat) :
    ¬ Ok2413 (xs.take gap) (xs.drop gap) ↔ GapWitness2413 xs gap := by
  classical
  constructor
  · intro h
    have he : ∃ a b c, a ∈ xs.take gap ∧ Pair b c (xs.drop gap) ∧ b < a ∧ a < c := by
      by_cases hn : ∃ a b c, a ∈ xs.take gap ∧ Pair b c (xs.drop gap) ∧ b < a ∧ a < c
      · exact hn
      · have hok : Ok2413 (xs.take gap) (xs.drop gap) := by
          intro a b c ha hp hba hac
          exact hn ⟨a,b,c,ha,hp,hba,hac⟩
        exact False.elim (h hok)
    rcases he with ⟨a,b,c,ha,hp,hba,hac⟩
    rcases (mem_take_iff (xs := xs) (gap := gap)).mp ha with ⟨i,hig,hi⟩
    rcases (pair_drop_iff (xs := xs) (gap := gap)).mp hp with ⟨j,k,hgj,hjk,hk,hb,hc⟩
    exact ⟨i,j,k,a,b,c,hig,hgj,hjk,hk,hi,hb,hc,hba,hac⟩
  · rintro ⟨i,j,k,a,b,c,hig,hgj,hjk,hk,hi,hb,hc,hba,hac⟩ hok
    exact hok
      ((mem_take_iff (xs := xs) (gap := gap)).mpr ⟨i,hig,hi⟩)
      ((pair_drop_iff (xs := xs) (gap := gap)).mpr ⟨j,k,hgj,hjk,hk,hb,hc⟩)
      hba hac

theorem not_ok3142_take_drop (xs : Seq) (gap : Nat) :
    ¬ Ok3142 (xs.take gap) (xs.drop gap) ↔ GapWitness3142 xs gap := by
  classical
  constructor
  · intro h
    have he : ∃ a b c, Pair a b (xs.take gap) ∧ c ∈ xs.drop gap ∧ b < c ∧ c < a := by
      by_cases hn : ∃ a b c, Pair a b (xs.take gap) ∧ c ∈ xs.drop gap ∧ b < c ∧ c < a
      · exact hn
      · have hok : Ok3142 (xs.take gap) (xs.drop gap) := by
          intro a b c hp hc hbc hca
          exact hn ⟨a,b,c,hp,hc,hbc,hca⟩
        exact False.elim (h hok)
    rcases he with ⟨a,b,c,hp,hc,hbc,hca⟩
    rcases (pair_take_iff (xs := xs) (gap := gap)).mp hp with ⟨i,j,hij,hjg,hi,hj⟩
    rcases (mem_drop_iff (xs := xs) (gap := gap)).mp hc with ⟨k,hgk,hk,hc⟩
    exact ⟨i,j,k,a,b,c,hij,hjg,hgk,hk,hi,hj,hc,hbc,hca⟩
  · rintro ⟨i,j,k,a,b,c,hij,hjg,hgk,hk,hi,hj,hc,hbc,hca⟩ hok
    exact hok
      ((pair_take_iff (xs := xs) (gap := gap)).mpr ⟨i,j,hij,hjg,hi,hj⟩)
      ((mem_drop_iff (xs := xs) (gap := gap)).mpr ⟨k,hgk,hk,hc⟩)
      hbc hca

end History.Geo

end

/- TracePointwise.lean -/
section

namespace WilfBirchTrace

open Wilf

def DescentBit {n : Nat} (p : Permutation n) (i : Fin n) : Bool := decide (
  if h : i.val + 1 < n then
    (p.inverse ⟨i.val + 1, h⟩).val < (p.inverse i).val
  else False)

def RecordBit {n : Nat} (p : Permutation n) (i : Fin n) : Bool := decide (
  ∀ j : Fin n, j.val < i.val → (p.inverse i).val < (p.inverse j).val)

theorem filter_enum_eq_of_bits {α : Type} (xs : List α) (f g : α → Bool)
    (h : ∀ x, x ∈ xs → f x = g x) : xs.filter f = xs.filter g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx := h x (by simp)
      have ht : xs.filter f = xs.filter g := by
        apply ih
        intro y hy
        exact h y (by simp [hy])
      cases hfx : f x with
      | false =>
          have hgx : g x = false := by rw [← hx, hfx]
          simp [hfx, hgx, ht]
      | true =>
          have hgx : g x = true := by rw [← hx, hfx]
          simp [hfx, hgx, ht]

theorem inverseDescents_eq_of_pointwise {n : Nat} {p q : Permutation n}
    (h : ∀ i : Fin n, DescentBit p i ↔ DescentBit q i) :
    Wilf.inverseDescents p = Wilf.inverseDescents q := by
  unfold Wilf.inverseDescents
  apply filter_enum_eq_of_bits
  intro i hi
  simpa [DescentBit] using h i

theorem inverseRecords_eq_of_pointwise {n : Nat} {p q : Permutation n}
    (h : ∀ i : Fin n, RecordBit p i ↔ RecordBit q i) :
    Wilf.inverseLeftToRightMinima p = Wilf.inverseLeftToRightMinima q := by
  unfold Wilf.inverseLeftToRightMinima
  apply filter_enum_eq_of_bits
  intro i hi
  simpa [RecordBit] using h i


end WilfBirchTrace

end

/- Words.lean -/
section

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

end

/- Trail.lean -/
section

namespace Wilf
open History History.Geo

variable {n : Nat}

/-- The four combinations of a descent into the new value and a new
record of the inverse are distinguishable on the trace. -/
def token (d r : Bool) : Letter :=
  if d then (if r then .reset else .down) else (if r then .first else .up)

theorem token_inj {a b c d : Bool} (h : token a b = token c d) : a = c ∧ b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [token] at *

def enters (p : Permutation n) (i : Fin n) : Bool :=
  if i.val = 0 then false else inverseDescentBitBool p (i.val-1)

def stamp (p : Permutation n) (i : Fin n) : Letter :=
  token (enters p i) (inverseLeftRecordAt p i.val i.isLt)

def trail (p : Permutation n) : Word := List.ofFn (stamp p)

@[simp] theorem trail_length (p : Permutation n) : (trail p).length = n := by simp [trail]

theorem stamp_old (p : Permutation n) (g : Fin (n+1)) (i : Fin n) :
    stamp (grow p g) i.castSucc = stamp p i := by
  have hg := Nat.le_of_lt_succ g.isLt
  unfold stamp grow
  simp only [show i.castSucc.val = i.val from rfl,insertPermutation_inverseLeftRecordAt_old p g.val i.val hg i.isLt]
  apply congrArg (fun b => token b _)
  unfold enters
  simp only [show i.castSucc.val = i.val from rfl]
  by_cases hv : i.val = 0
  · simp [hv]
  · have hi : i.val - 1 + 1 < n := by omega
    have hi' : i.val - 1 + 1 < n+1 := by omega
    simp only [hv,↓reduceIte,inverseDescentBitBool,hi,hi',insertPermutation_inverseDescentAt_old]

theorem read_pos (p : Permutation n) (i : Fin n) : p.read (position p i) = i.val := by
  simp [position,Permutation.read,p.values_inverse]

theorem read_inv (p : Permutation n) {i j : Nat} (hi : i < n) (hj : j < n)
    (eq : p.read i = j) : i = position p ⟨j,hj⟩ := by
  have e : p.values ⟨i,hi⟩ = ⟨j,hj⟩ := Fin.ext (by simpa [Permutation.read,hi] using eq)
  unfold position
  rw [← e,p.inverse_values]

theorem read_lt (p : Permutation n) {i : Nat} (hi : i < n) : p.read i < n := by
  simp [Permutation.read,hi]

theorem wins_iff (p : Permutation n) (g : Fin (n+1)) (hn : 0 < n) :
    Wins 0 ((word p).take g.val) ((word p).drop g.val) ↔
      g.val ≤ position p ⟨n-1,by omega⟩ := by
  let top : Fin n := ⟨n-1,by omega⟩
  have ht : position p top < n := (p.inverse top).isLt
  have hg := Nat.le_of_lt_succ g.isLt
  constructor
  · rintro (⟨hz,_⟩|⟨x,hx,h⟩)
    · omega
    · change g.val ≤ position p top
      apply Nat.le_of_not_lt
      intro he
      have hm := (word_take (p := p) (a := top.val) hg).mpr ⟨_,he,read_pos p top⟩
      have hbig : n - 1 < x := h _ hm
      obtain ⟨i,_,hi,rfl⟩ := word_drop.mp hx
      have := read_lt p hi
      omega
  · intro h
    refine .inr ⟨top.val,word_drop.mpr ⟨_,h,ht,read_pos p top⟩,?_⟩
    intro a ha
    obtain ⟨i,hi,rfl⟩ := (word_take hg).mp ha
    have hin : i < n := by omega
    have he := read_lt p hin
    change p.read i < n - 1
    by_cases eq : p.read i = n-1
    · have := read_inv p hin (show n-1 < n by omega) eq
      omega
    · omega

theorem stamp_new (p : Permutation n) (g : Fin (n+1)) :
    stamp (grow p g) (Fin.last n) = (move 0 true n (gapAt (word p) g.val)).1 := by
  have hg := Nat.le_of_lt_succ g.isLt
  cases n with
  | zero =>
    have e : word p = [] := by simp [word]
    simp [stamp,enters,inverseLeftRecordAt,move,gapAt,e,token]
  | succ n =>
    have hn : 0 < n+1 := Nat.zero_lt_succ _
    have d : enters (grow p g) (Fin.last (n+1)) =
        decide (g.val ≤ position p ⟨n,by omega⟩) := by
      simp only [enters,Fin.val_last,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,
        inverseDescentBitBool,Nat.lt_succ_self,grow]
      exact insertPermutation_inverseDescentAt_top p g.val n hg rfl
    have recd : inverseLeftRecordAt (grow p g) (n+1) (by omega) = decide (g.val = 0) :=
      insertPermutation_inverseLeftRecordAt_top p g.val hg hn
    have w := wins_iff p g hn
    have htake : (word p).take g.val = [] ↔ g.val = 0 := by
      rw [← List.length_eq_zero_iff,take_length]
    have hs : (word p).drop g.val ≠ [] ∨ g.val ≠ 0 := by
      by_cases he : g.val = 0
      · left
        rw [he,List.drop_zero]
        intro hz
        have := word_length p
        rw [hz] at this
        simp at this
      · exact .inr he
    unfold stamp
    simp only [d,Fin.val_last,recd]
    by_cases he : g.val = 0
    · have he' : (word p).drop g.val ≠ [] := hs.resolve_right (fun h => h he)
      rw [he,List.drop_zero] at he'
      simp [move,gapAt,token,he,he']
    · have ht := mt htake.mp he
      simp [move,gapAt,ht,token,he,direction,w]

theorem trail_grow (p : Permutation n) (g : Fin (n+1)) :
    trail (grow p g) = trail p ++ [(move 0 true n (gapAt (word p) g.val)).1] := by
  unfold trail
  rw [List.ofFn_succ_last]
  simp only [stamp_old,stamp_new]


theorem trail_stamp {p q : Permutation n} (e : trail p = trail q) (i : Fin n) :
    stamp p i = stamp q i := by
  have he := congrArg (fun l : Word => l[i.val]?) e
  simpa [trail,i.isLt] using he

theorem trail_descents {p q : Permutation n} (e : trail p = trail q) :
    inverseDescents p = inverseDescents q := by
  apply WilfBirchTrace.inverseDescents_eq_of_pointwise
  intro i
  by_cases hi : i.val + 1 < n
  · have hd := (token_inj (trail_stamp e ⟨i.val+1,hi⟩)).1
    have dd : WilfBirchTrace.DescentBit p i = WilfBirchTrace.DescentBit q i := by
      simpa [WilfBirchTrace.DescentBit,enters,inverseDescentBitBool,
        inverseDescentAt,position,hi] using hd
    rw [dd]
  · simp [WilfBirchTrace.DescentBit,hi]

theorem record_bit (p : Permutation n) (i : Fin n) :
    inverseLeftRecordAt p i.val i.isLt = WilfBirchTrace.RecordBit p i := by
  unfold inverseLeftRecordAt WilfBirchTrace.RecordBit
  apply decide_eq_decide.mpr
  constructor
  · intro h j hj
    exact h ⟨j.val,hj⟩
  · intro h j
    exact h ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩ j.isLt

theorem trail_records {p q : Permutation n} (e : trail p = trail q) :
    inverseLeftToRightMinima p = inverseLeftToRightMinima q := by
  apply WilfBirchTrace.inverseRecords_eq_of_pointwise
  intro i
  have hh := (token_inj (trail_stamp e i)).2
  rw [← record_bit,← record_bit,hh]

end Wilf

end

/- Statistics.lean -/
section

namespace Wilf
open History History.Geo

variable {n : Nat}

theorem pick_filter {α : Type} (xs : List α) (f : α → Cut) (F : Pred)
    (G : α → Bool) (h : ∀ i, F (f i).1 (f i).2 ↔ G i = true) :
    pick F (xs.map f) = (xs.filter G).map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons]
    by_cases he : G a = true
    · rw [pick_yes ((h a).mpr he),ih]
      simp [he]
    · rw [pick_no (mt (h a).mp he),ih]
      simp [he]

theorem full_count (m : Side) (p : Permutation n) (f : Fin (n+1) → Bool)
    (hf : ∀ i, Main m (grow p i) ↔ f i = true) (hp : Main m p) :
    weight m false 0 (word p) + 1 = ((indices (n+1)).filter f).length := by
  have e : (pick (Basic m) (gaps (word p))).length = weight m false 0 (word p) + 1 := by
    rw [gaps_start, pick_yes (q := ([],word p)) (active_false.mp (front_ok m false 0 _))]
    rfl
  rw [← e,gaps_word,pick_filter _ _ _ f, List.length_map]
  intro i
  rw [← hf,main_grow]
  exact ⟨fun h => ⟨hp,h⟩,fun h => h.2⟩

theorem grow_read (p : Permutation n) (g : Fin (n+1)) :
    (grow p g).read = insertRead p g := by
  funext i
  rw [grow,insertPermutation_read]
  rfl

theorem activeA_label (p : A n) :
    (ActiveA p).length = weight .A false 0 (word p.val) + 1 := by
  classical
  unfold ActiveA
  symm
  apply full_count .A p.val _ _ p.property
  intro i
  simp only [Main,Avoids,grow_read,decide_eq_true_eq]

theorem activeB_label (p : B n) :
    (ActiveB p).length = weight .B false 0 (word p.val) + 1 := by
  classical
  unfold ActiveB
  symm
  apply full_count .B p.val _ _ p.property
  intro i
  simp only [Main,Avoids,grow_read,decide_eq_true_eq]

theorem positive_pick (F : Pred) (w : Seq) :
    pick F (posGaps w) = pick (fun l s => l ≠ [] ∧ F l s) (gaps w) := by
  rw [gaps_start w,pick_no (by simp)]
  apply pick_congr
  rintro ⟨l,s⟩ hm
  exact ⟨fun h => ⟨(mem_pos.mp hm).2,h⟩,fun h => h.2⟩

theorem strong_cut (p : Permutation n) (i : Fin n) :
    ((word p).take i.val ≠ [] ∧
      Strong 0 ((word p).take i.val) ((word p).drop i.val)) ↔ IsSkewCut p i.val := by
  have hg := Nat.le_of_lt i.isLt
  have hn : (word p).take i.val ≠ [] ↔ 0 < i.val := by
    rw [← List.length_pos_iff,List.length_take,word_length,Nat.min_eq_left hg]
  rw [hn]
  constructor
  · rintro ⟨hi,_,h⟩
    exact ⟨hi,i.isLt,fun a b ha hb hb' => h _ (word_drop.mpr ⟨b,hb,hb',rfl⟩)
      _ ((word_take hg).mpr ⟨a,ha,rfl⟩)⟩
  · rintro ⟨hi,_,h⟩
    refine ⟨hi,fun _ _ => Nat.zero_le _,?_⟩
    intro y hy x hx
    obtain ⟨a,ha,rfl⟩ := (word_take hg).mp hx
    obtain ⟨b,hb,hb',rfl⟩ := word_drop.mp hy
    exact h a b ha hb hb'

theorem skew_label (p : Permutation n) :
    skewComponentCount p = weight .A true 0 (word p) := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [skewComponentCount,word,weight_zero]
  unfold skewComponentCount
  rw [dif_neg hn]
  change 1 + _ = (pick (Strong 0) (posGaps (word p))).length
  rw [positive_pick, gaps_word]
  let F : Pred := fun l s => l ≠ [] ∧ Strong 0 l s
  let f := fun i : Fin n => gapAt (word p) i.val
  have he : (indices (n+1)).map (fun i => gapAt (word p) i.val) =
      (indices n).map f ++ [gapAt (word p) n] := by
    rw [map_indices,List.ofFn_succ_last,map_indices]
    rfl
  have hl : F (gapAt (word p) n).1 (gapAt (word p) n).2 := by
    have eq : gapAt (word p) n = (word p,[]) := by
      generalize hw : word p = w
      have e := word_length p
      rw [hw] at e
      change (w.take n,w.drop n) = _
      rw [← e]; simp
    rw [eq]
    refine ⟨?_,fun _ _ => Nat.zero_le _,by simp [Lower]⟩
    intro hw
    apply hn
    exact (word_length p).symm.trans (congrArg List.length hw)
  have hk : ∀ i : Fin n, F (f i).1 (f i).2 ↔ decide (IsSkewCut p i.val) = true :=
    fun i => by rw [decide_eq_true_eq]; exact strong_cut p i
  rw [he,pick_append,pick_yes (F := F) (q := gapAt (word p) n) hl,pick_nil,
      pick_filter _ f F _ hk,List.length_append,List.length_map]
  simp only [List.length_cons,List.length_nil,Nat.zero_add]
  exact Nat.add_comm _ _

end Wilf

end

/- Counts.lean -/
section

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

end

/- FiniteFibers.lean -/
section

/-!
Fiberwise transfer for a statistic-labelled correspondence. This uses only
the standard Lean environment, not Mathlib's Fintype/Finset layer.
-/

universe u v w

structure InversePair (α : Type u) (β : Type v) where
  forward : α → β
  backward : β → α
  left_inv : ∀ a, backward (forward a) = a
  right_inv : ∀ b, forward (backward b) = b

/-- A complete duplicate-free finite enumeration, represented by mutually
inverse rank and decode functions into a finite initial segment. -/
structure FiniteIndex (α : Type u) where
  size : Nat
  index : α → Fin size
  decode : Fin size → α
  decode_index : ∀ a, decode (index a) = a
  index_decode : ∀ i, index (decode i) = i

def FiniteIndex.asPair {α : Type u} (e : FiniteIndex α) :
    InversePair α (Fin e.size) where
  forward := e.index
  backward := e.decode
  left_inv := e.decode_index
  right_inv := e.index_decode

def finRankPair {n m : Nat} (h : n = m) : InversePair (Fin n) (Fin m) where
  forward := Fin.cast h
  backward := Fin.cast h.symm
  left_inv := by intro i; apply Fin.ext; rfl
  right_inv := by intro i; apply Fin.ext; rfl

def Fiber {α : Type u} {σ : Type w} (key : α → σ) (s : σ) :=
  {a : α // key a = s}

abbrev FiberCode {α : Type u} {σ : Type w} (key : α → σ) :=
  Sigma fun s : σ => Fiber key s

def packFiber {α : Type u} {σ : Type w} (key : α → σ) (a : α) : FiberCode key :=
  ⟨key a, ⟨a, rfl⟩⟩

def unpackFiber {α : Type u} {σ : Type w} (key : α → σ) (z : FiberCode key) : α :=
  z.2.1

def fiberPacking {α : Type u} {σ : Type w} (key : α → σ) :
    InversePair α (FiberCode key) where
  forward := packFiber key
  backward := unpackFiber key
  left_inv := by intro a; rfl
  right_inv := by
    intro z
    rcases z with ⟨s, a, h⟩
    cases h
    rfl

def InversePair.symm {α : Type u} {β : Type v} (e : InversePair α β) :
    InversePair β α where
  forward := e.backward
  backward := e.forward
  left_inv := e.right_inv
  right_inv := e.left_inv

def InversePair.comp {α : Type u} {β : Type v} {γ : Type w}
    (after : InversePair β γ) (before : InversePair α β) :
    InversePair α γ where
  forward := fun a => after.forward (before.forward a)
  backward := fun c => before.backward (after.backward c)
  left_inv := by intro a; rw [after.left_inv, before.left_inv]
  right_inv := by intro c; rw [before.right_inv, after.right_inv]

def matchFiberCodes {α : Type u} {β : Type v} {σ : Type w}
    (keyA : α → σ) (keyB : β → σ)
    (fiberMatch : ∀ s, InversePair (Fiber keyA s) (Fiber keyB s)) :
    InversePair (FiberCode keyA) (FiberCode keyB) where
  forward z := ⟨z.1, (fiberMatch z.1).forward z.2⟩
  backward z := ⟨z.1, (fiberMatch z.1).backward z.2⟩
  left_inv := by
    intro z
    rcases z with ⟨s, x⟩
    change Sigma.mk s ((fiberMatch s).backward ((fiberMatch s).forward x)) = Sigma.mk s x
    exact Sigma.ext rfl (by
      have h := (fiberMatch s).left_inv x
      simpa only [h] using (HEq.rfl : x ≍ x))
  right_inv := by
    intro z
    rcases z with ⟨s, y⟩
    change Sigma.mk s ((fiberMatch s).forward ((fiberMatch s).backward y)) = Sigma.mk s y
    exact Sigma.ext rfl (by
      have h := (fiberMatch s).right_inv y
      simpa only [h] using (HEq.rfl : y ≍ y))

/-- Fiberwise inverse pairs lift to an inverse pair of the complete objects. -/
def matchFibers {α : Type u} {β : Type v} {σ : Type w}
    (keyA : α → σ) (keyB : β → σ)
    (fiberMatch : ∀ s, InversePair (Fiber keyA s) (Fiber keyB s)) :
    InversePair α β :=
  InversePair.comp (fiberPacking keyB).symm
    (InversePair.comp (matchFiberCodes keyA keyB fiberMatch) (fiberPacking keyA))

def finiteIndexFiberPair {α : Type u} {β : Type v} {σ : Type w}
    (keyA : α → σ) (keyB : β → σ)
    (enumA : ∀ s, FiniteIndex (Fiber keyA s))
    (enumB : ∀ s, FiniteIndex (Fiber keyB s))
    (sameSize : ∀ s, (enumA s).size = (enumB s).size) :
    ∀ s, InversePair (Fiber keyA s) (Fiber keyB s) := by
  intro s
  exact InversePair.comp (enumB s).asPair.symm
    (InversePair.comp (finRankPair (sameSize s)) (enumA s).asPair)

/-- Equal finite cardinalities in every labelled fiber, witnessed by complete
finite indices, give a label-preserving global inverse pair. -/
def matchFibersOfFiniteIndices {α : Type u} {β : Type v} {σ : Type w}
    (keyA : α → σ) (keyB : β → σ)
    (enumA : ∀ s, FiniteIndex (Fiber keyA s))
    (enumB : ∀ s, FiniteIndex (Fiber keyB s))
    (sameSize : ∀ s, (enumA s).size = (enumB s).size) :
    InversePair α β :=
  matchFibers keyA keyB (finiteIndexFiberPair keyA keyB enumA enumB sameSize)

theorem matchFibers_preservesKey {α : Type u} {β : Type v} {σ : Type w}
    (keyA : α → σ) (keyB : β → σ)
    (fiberMatch : ∀ s, InversePair (Fiber keyA s) (Fiber keyB s))
    (a : α) : keyB ((matchFibers keyA keyB fiberMatch).forward a) = keyA a := by
  change keyB ((fiberMatch (keyA a)).forward ⟨a, rfl⟩).val = keyA a
  exact (fiberMatch (keyA a)).forward ⟨a, rfl⟩ |>.property

theorem matchFibers_preservesKey_backward {α : Type u} {β : Type v} {σ : Type w}
    (keyA : α → σ) (keyB : β → σ)
    (fiberMatch : ∀ s, InversePair (Fiber keyA s) (Fiber keyB s))
    (b : β) : keyA ((matchFibers keyA keyB fiberMatch).backward b) = keyB b := by
  change keyA ((fiberMatch (keyB b)).backward ⟨b, rfl⟩).val = keyB b
  exact (fiberMatch (keyB b)).backward ⟨b, rfl⟩ |>.property

theorem matchFibersOfFiniteIndices_preservesKey {α : Type u} {β : Type v} {σ : Type w}
    (keyA : α → σ) (keyB : β → σ)
    (enumA : ∀ s, FiniteIndex (Fiber keyA s))
    (enumB : ∀ s, FiniteIndex (Fiber keyB s))
    (sameSize : ∀ s, (enumA s).size = (enumB s).size)
    (a : α) :
    keyB ((matchFibersOfFiniteIndices keyA keyB enumA enumB sameSize).forward a) = keyA a :=
  matchFibers_preservesKey keyA keyB
    (finiteIndexFiberPair keyA keyB enumA enumB sameSize) a

end

/- ListFiberIndex.lean -/
section

universe u v

namespace Wilf

private theorem get_idxOf_of_nodup {α : Type u} [BEq α] [LawfulBEq α]
    {xs : List α} (hn : xs.Nodup) {a : α} (ha : a ∈ xs) :
    xs.get ⟨xs.idxOf a, List.idxOf_lt_length_of_mem ha⟩ = a := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
      have hnd := List.nodup_cons.mp hn
      cases ha with
      | head =>
        simp
      | tail _ htail =>
        have hne : x ≠ a := by
          intro heq
          subst a
          exact hnd.1 htail
        have hbeq : (x == a) = false := beq_eq_false_iff_ne.mpr hne
        have ih' := ih hnd.2 htail
        simpa [List.idxOf_cons, hbeq] using ih'

private theorem idxOf_get_of_nodup {α : Type u} [BEq α] [LawfulBEq α]
    (xs : List α) (hn : xs.Nodup) (i : Fin xs.length) :
    xs.idxOf (xs.get i) = i.val := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
      have hnd := List.nodup_cons.mp hn
      cases i using Fin.cases with
      | zero => simp
      | succ i =>
          have hm : xs.get i ∈ xs := List.get_mem xs i
          have hne : x ≠ xs.get i := by
            intro heq
            apply hnd.1
            rw [heq]
            exact hm
          have hbeq : (x == xs.get i) = false := beq_eq_false_iff_ne.mpr hne
          have ih' := ih hnd.2 i
          have hget : (x :: xs).get i.succ = xs.get i := by simp
          rw [hget]
          rw [List.idxOf_cons, hbeq, ih']
          rfl

/-- A complete duplicate-free list enumerates the subtype of elements
satisfying its exact membership predicate. The index has the list's length. -/
noncomputable def finiteIndexOfList {α : Type u} [DecidableEq α]
    (xs : List α) (P : α → Prop) (nodup : xs.Nodup)
    (complete : ∀ x, x ∈ xs ↔ P x) : FiniteIndex {x : α // P x} := by
  classical
  letI : BEq α := inferInstance
  letI : LawfulBEq α := inferInstance
  exact {
    size := xs.length
    index x := ⟨xs.idxOf x.1, by
      apply List.idxOf_lt_length_of_mem
      exact complete x.1 |>.mpr x.2⟩
    decode i := ⟨xs.get i, (complete (xs.get i)).mp (List.get_mem xs i)⟩
    decode_index x := by
      apply Subtype.ext
      exact get_idxOf_of_nodup nodup ((complete x.1).mpr x.2)
    index_decode i := by
      apply Fin.ext
      exact idxOf_get_of_nodup xs nodup i }

/-- Specialization for a key-labeled finite class. Taking `α` to be `A n`,
`B n`, or a concrete history type gives the finite index of one exact
statistic fiber from its complete duplicate-free list. -/
noncomputable def finiteIndexOfFiberList {α : Type u} {σ : Type v}
    [DecidableEq α] (key : α → σ) (s : σ) (xs : List α)
    (nodup : xs.Nodup) (complete : ∀ x, x ∈ xs ↔ key x = s) :
    FiniteIndex (Fiber key s) :=
  finiteIndexOfList xs (fun x => key x = s) nodup complete


end Wilf

end

/- ParentUniqueBirch.lean -/
section

namespace WilfBirchDelete

open Wilf

theorem permutation_ext_values {n : Nat} {p q : Permutation n}
    (hvalues : p.values = q.values) : p = q := by
  cases p with
  | mk pv pi hpInv hpVal =>
    cases q with
    | mk qv qi hqInv hqVal =>
      change pv = qv at hvalues
      subst qv
      have hinj : Function.Injective pv := by
        intro x y h
        have h' := congrArg pi h
        simpa [hpInv] using h'
      have hInv : pi = qi := funext fun j => hinj (by
        calc
          pv (pi j) = j := hpVal j
          _ = pv (qi j) := (hqVal j).symm)
      subst qi
      rfl

def shiftOld (gap i : Nat) : Nat := if i < gap then i else i + 1

theorem insert_shiftOld_read {n gap i : Nat} (p : Permutation n) :
    insert p.read gap n (shiftOld gap i) = p.read i := by
  by_cases h : i < gap
  · simp [Wilf.insert, shiftOld, h]
  · have hnot : ¬ i + 1 < gap := by omega
    have hne : i + 1 ≠ gap := by omega
    simp [Wilf.insert, shiftOld, h, hnot, hne]

/-- With the gap fixed, equality of inserted children recovers the parent.
This proves the parent part of injectivity independently of the gap theorem. -/
theorem insertPermutation_parent_unique {n : Nat} {p q : Permutation n}
    {gap : Nat} (hg : gap ≤ n)
    (heq : insertPermutation p gap hg = insertPermutation q gap hg) : p = q := by
  have hread : ∀ i : Fin n, p.read i.val = q.read i.val := by
    intro i
    have h := congrArg (fun x : Permutation (n + 1) => x.read (shiftOld gap i.val)) heq
    change (insertPermutation p gap hg).read (shiftOld gap i.val) =
      (insertPermutation q gap hg).read (shiftOld gap i.val) at h
    rw [insertPermutation_read p gap hg, insertPermutation_read q gap hg,
      insert_shiftOld_read, insert_shiftOld_read] at h
    exact h
  have hvalues : p.values = q.values := by
    funext i
    apply Fin.ext
    have h := hread i
    simpa [Permutation.read] using h
  exact permutation_ext_values hvalues

/-- The full insertion input (parent together with a finite gap) is uniquely
recoverable from the typed child. -/
def insertInputMap {n : Nat} (x : Permutation n × Fin (n + 1)) : Permutation (n + 1) :=
  insertPermutation x.1 x.2.val (by omega)

theorem insertInputMap_injective {n : Nat} : Function.Injective (@insertInputMap n) := by
  intro x y heq
  rcases x with ⟨p, g⟩
  rcases y with ⟨q, h⟩
  have hgap : g.val = h.val := by
    have hi := congrArg (fun z : Permutation (n + 1) => (z.inverse ⟨n, by omega⟩).val) heq
    simpa [insertInputMap, insertPermutation, insertPermutationInverse] using hi
  have hFin : g = h := Fin.ext hgap
  subst h
  have hpq : p = q := by
    have hparent : insertPermutation p g.val (by omega) =
        insertPermutation q g.val (by omega) := by
      simpa [insertInputMap] using heq
    exact insertPermutation_parent_unique (gap := g.val) (by omega) hparent
  cases hpq
  rfl


end WilfBirchDelete

end

/- DeleteMax.lean -/
section

namespace Wilf

def deletionShift (gap i : Nat) : Nat := if i < gap then i else i + 1
def deletionUnshift (gap i : Nat) : Nat := if i < gap then i else i - 1

def maxPosition {n : Nat} (q : Permutation (n + 1)) : Fin (n + 1) :=
  q.inverse ⟨n, by omega⟩

theorem values_injective {n : Nat} (q : Permutation n) {i j : Fin n}
    (h : q.values i = q.values j) : i = j := by
  have hinv := congrArg q.inverse h
  simpa only [q.inverse_values] using hinv

theorem deletion_unshift_shift (gap i : Nat) :
    deletionUnshift gap (deletionShift gap i) = i := by
  by_cases h : i < gap <;> simp [deletionUnshift, deletionShift, h] <;> omega

theorem deletion_shift_unshift (gap i : Nat) (h : i ≠ gap) :
    deletionShift gap (deletionUnshift gap i) = i := by
  by_cases hlt : i < gap
  · simp [deletionShift, deletionUnshift, hlt]
  · have hgt : gap < i := by omega
    have hnot : ¬ i - 1 < gap := by omega
    simp [deletionShift, deletionUnshift, hlt, hnot]
    omega

def deleteMaxIndex {n : Nat} (q : Permutation (n + 1)) (i : Fin n) : Fin (n + 1) :=
  ⟨deletionShift (maxPosition q).val i.val, by
    by_cases h : i.val < (maxPosition q).val
    · simp [deletionShift, h]
      omega
    · simp [deletionShift, h]⟩

theorem deleteMaxIndex_ne {n : Nat} (q : Permutation (n + 1)) (i : Fin n) :
    deleteMaxIndex q i ≠ maxPosition q := by
  apply Fin.ne_of_val_ne
  unfold deleteMaxIndex deletionShift
  by_cases h : i.val < (maxPosition q).val
  · simp [h]
    omega
  · simp [h]
    omega

def deleteMaxValues {n : Nat} (q : Permutation (n + 1)) : Fin n → Fin n := fun i =>
  let j := deleteMaxIndex q i
  let v := q.values j
  ⟨v.val, by
    have hne : j ≠ maxPosition q := deleteMaxIndex_ne q i
    have hvmax : q.values (maxPosition q) = ⟨n, by omega⟩ := q.values_inverse _
    have hval : v.val ≠ n := by
      intro h
      have heq : v = ⟨n, by omega⟩ := Fin.ext h
      have hji : q.values j = q.values (maxPosition q) := by
        calc
          q.values j = v := rfl
          _ = ⟨n, by omega⟩ := heq
          _ = q.values (maxPosition q) := hvmax.symm
      have hj := values_injective q hji
      exact hne (by simpa [j] using hj)
    have hv := v.isLt
    omega⟩

theorem deleteMaxInverseIndex_ne {n : Nat} (q : Permutation (n + 1)) (j : Fin n) :
    q.inverse (⟨j.val, by omega⟩ : Fin (n + 1)) ≠ maxPosition q := by
  intro h
  have hval := congrArg q.values h
  have hleft : q.values (q.inverse (⟨j.val, by omega⟩ : Fin (n + 1))) = ⟨j.val, by omega⟩ :=
    q.values_inverse _
  have hright : q.values (maxPosition q) = ⟨n, by omega⟩ := q.values_inverse _
  rw [h] at hleft
  rw [hright] at hleft
  have := congrArg Fin.val hleft
  change n = j.val at this
  omega

def deleteMaxInverse {n : Nat} (q : Permutation (n + 1)) : Fin n → Fin n := fun j =>
  let k := q.inverse (⟨j.val, by omega⟩ : Fin (n + 1))
  ⟨deletionUnshift (maxPosition q).val k.val, by
    have hk := k.isLt
    have hne : k ≠ maxPosition q := deleteMaxInverseIndex_ne q j
    unfold deletionUnshift
    split
    · omega
    · have hgt : (maxPosition q).val < k.val := by omega
      omega⟩

end Wilf

namespace Wilf

def deleteMaxPermutation {n : Nat} (q : Permutation (n + 1)) : Permutation n where
  values := deleteMaxValues q
  inverse := deleteMaxInverse q
  inverse_values := by
    intro i
    apply Fin.ext
    let k := deleteMaxIndex q i
    let v := q.values k
    have hvlt : v.val < n := by
      have hne := deleteMaxIndex_ne q i
      have hvmax : q.values (maxPosition q) = ⟨n, by omega⟩ := q.values_inverse _
      have hval' : v.val ≠ n := by
        intro h
        have heq : v = ⟨n, by omega⟩ := Fin.ext h
        have hji : q.values k = q.values (maxPosition q) := by
          calc
            q.values k = v := rfl
            _ = ⟨n, by omega⟩ := heq
            _ = q.values (maxPosition q) := hvmax.symm
        have hj := values_injective q hji
        exact hne (by simpa [k] using hj)
      omega
    have hval : (⟨v.val, by omega⟩ : Fin (n + 1)) = v := by
      apply Fin.ext
      rfl
    change deletionUnshift (maxPosition q).val
      (q.inverse (⟨v.val, by omega⟩ : Fin (n + 1))).val = i.val
    have hk := q.inverse_values k
    rw [hval, hk]
    exact deletion_unshift_shift (maxPosition q).val i.val
  values_inverse := by
    intro j
    apply Fin.ext
    let k := q.inverse (⟨j.val, by omega⟩ : Fin (n + 1))
    have hne : k ≠ maxPosition q := deleteMaxInverseIndex_ne q j
    have hneval : k.val ≠ (maxPosition q).val := by
      intro h
      exact hne (Fin.ext h)
    have hshift := deletion_shift_unshift (maxPosition q).val k.val hneval
    have hindex : deleteMaxIndex q (deleteMaxInverse q j) = k := by
      apply Fin.ext
      exact hshift
    change (q.values (deleteMaxIndex q (deleteMaxInverse q j))).val = j.val
    rw [hindex]
    have hq := q.values_inverse (⟨j.val, by omega⟩ : Fin (n + 1))
    exact congrArg Fin.val hq

end Wilf

end

/- Reconstruct.lean -/
section

namespace Wilf

theorem deleteMax_read {n : Nat} (q : Permutation (n + 1)) (i : Nat) (hi : i < n) :
    (deleteMaxPermutation q).read i = q.read (deletionShift (maxPosition q).val i) := by
  have hshift : deletionShift (maxPosition q).val i < n + 1 := by
    by_cases h : i < (maxPosition q).val
    · simp [deletionShift, h]
      omega
    · simp [deletionShift, h]
      omega
  unfold Permutation.read
  rw [dif_pos hi, dif_pos hshift]
  simp [deleteMaxPermutation, deleteMaxValues, deleteMaxIndex, deletionShift]

theorem permutation_eq_of_read_eq {n : Nat} {p q : Permutation n}
    (h : ∀ i, p.read i = q.read i) : p = q := by
  have hv : p.values = q.values := by
    funext i
    apply Fin.ext
    simpa [Permutation.read] using h i.val
  have hi : p.inverse = q.inverse := by
    funext j
    have hvj : p.values (q.inverse j) = j := by rw [hv]; exact q.values_inverse j
    calc
      p.inverse j = p.inverse (p.values (q.inverse j)) := by rw [hvj]
      _ = q.inverse j := p.inverse_values _
  cases p
  cases q
  simp_all

theorem insert_deleteMax_reconstruct {n : Nat} (q : Permutation (n + 1)) :
    insertPermutation (deleteMaxPermutation q) (maxPosition q).val
      (by have h := (maxPosition q).isLt; omega) = q := by
  apply permutation_eq_of_read_eq
  intro i
  by_cases hi : i < n + 1
  · let gap := (maxPosition q).val
    have hg : gap ≤ n := by have h := (maxPosition q).isLt; omega
    have hglt : gap < n + 1 := (maxPosition q).isLt
    have hmax : q.read gap = n := by
      have hidx : (⟨gap, hglt⟩ : Fin (n + 1)) = maxPosition q := Fin.ext rfl
      have hval : q.values (maxPosition q) = ⟨n, by omega⟩ := q.values_inverse _
      simp [Permutation.read, hglt, hidx, hval]
    have hins := insertPermutation_read (deleteMaxPermutation q) gap hg i
    change (insertPermutation (deleteMaxPermutation q) gap hg).read i = q.read i
    rw [hins]
    by_cases hgap : i = gap
    · simp [insert, hgap, hmax]
    · by_cases hleft : i < gap
      · have hold : i < n := by omega
        unfold insert
        simp only [if_pos hleft]
        rw [deleteMax_read q i hold]
        have hleft' : i < (maxPosition q).val := by simpa [gap] using hleft
        simp [deletionShift, hleft']
      · have hright : gap < i := by omega
        have hold : i - 1 < n := by omega
        unfold insert
        rw [if_neg hleft, if_neg hgap]
        rw [deleteMax_read q (i - 1) hold]
        have hs : deletionShift gap (i - 1) = i := by
          unfold deletionShift
          have hnot : ¬ i - 1 < gap := by omega
          simp [hnot]
          omega
        rw [hs]
  · rw [insertPermutation_read]
    have hleft : ¬ i < (maxPosition q).val := by have := (maxPosition q).isLt; omega
    have hgap : i ≠ (maxPosition q).val := by have := (maxPosition q).isLt; omega
    have htail : ¬ i - 1 < n := by omega
    simp [Permutation.read, hi, insert, hleft, hgap, htail]


end Wilf

end

/- Enumeration.lean -/
section

namespace Wilf
open History
variable {n : Nat} {α β σ : Type}

theorem ofFn_distinct {f : Fin n → α} (h : Function.Injective f) :
    (List.ofFn f).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨i,e⟩ := List.mem_ofFn.mp hm
      exact Fin.succ_ne_zero i (h e)
    · exact ih fun _ _ e => Fin.succ_inj.mp (h e)

theorem flat_distinct {xs : List α} {f : α → List β} (h : xs.Nodup)
    (hf : ∀ a, (f a).Nodup) (he : ∀ a b y, y ∈ f a → y ∈ f b → a = b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hd := List.nodup_cons.mp h
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨hf _,ih hd.2,?_⟩
    intro x hx y hy eq
    subst y
    obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hy
    exact hd.1 ((he a b x hx hm).symm ▸ hb)

theorem grow_inj {p q : Permutation n} {g h : Fin (n+1)}
    (e : grow p g = grow q h) : p = q ∧ g = h := by
  have hh : (p,g) = (q,h) := WilfBirchDelete.insertInputMap_injective e
  exact Prod.mk.inj hh

theorem mem_children (p : Permutation n) (q : Permutation (n+1)) :
    q ∈ children p ↔ ∃ g, grow p g = q := by
  rw [children,map_indices,List.mem_ofFn]

theorem perms_distinct (n) : (perms n).Nodup := by
  induction n with
  | zero => simp [perms]
  | succ n ih =>
    rw [perms]
    apply flat_distinct ih
    · intro p
      rw [children,map_indices]
      exact ofFn_distinct fun _ _ h => (grow_inj h).2
    · intro p q y hp hq
      obtain ⟨g,he⟩ := (mem_children _ _).mp hp
      obtain ⟨j,hf⟩ := (mem_children _ _).mp hq
      exact (grow_inj (he.trans hf.symm)).1

theorem perms_complete (p : Permutation n) : p ∈ perms n := by
  induction n with
  | zero =>
    have e : p = emptyP := by
      apply permutation_eq_of_read_eq
      intro i
      simp [Permutation.read]
    simp [perms,e]
  | succ n ih =>
    rw [perms,List.mem_flatMap]
    exact ⟨deleteMaxPermutation p,ih _,(mem_children _ _).mpr
      ⟨maxPosition p,insert_deleteMax_reconstruct p⟩⟩

theorem choose_distinct {xs : List α} (h : xs.Nodup) (P : α → Prop) :
    (chooseList xs P).Nodup := h.sublist (List.filter_sublist)

abbrev Family (m : Side) (n : Nat) := {p : Permutation n // Main m p}

noncomputable def part (m : Side) (key : Permutation n → σ) (s : σ) :=
  chooseList (perms n) (fun p => Main m p ∧ key p = s)

noncomputable def baseIndex (m : Side) (key : Permutation n → σ) (s : σ) :
    FiniteIndex {p : Permutation n // Main m p ∧ key p = s} := by
  classical
  exact finiteIndexOfList (part m key s) _ (choose_distinct (perms_distinct n) _)
    (fun p => mem_choose.trans ⟨fun h => h.2,fun h => ⟨perms_complete p,h⟩⟩)

noncomputable def index (m : Side) (key : Permutation n → σ) (s : σ) :
    FiniteIndex (Fiber (fun p : Family m n => key p.val) s) where
  size := (part m key s).length
  index x := (baseIndex m key s).index ⟨x.val.val,x.val.property,x.property⟩
  decode i :=
    let p := (baseIndex m key s).decode i
    ⟨⟨p.val,p.property.1⟩,p.property.2⟩
  decode_index x := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun p : {p : Permutation n // Main m p ∧ key p = s} => p.val)
      ((baseIndex m key s).decode_index
      ⟨x.val.val,x.val.property,x.property⟩)
  index_decode i := (baseIndex m key s).index_decode i

noncomputable def byRank (f g : Permutation n → σ)
    (e : ∀ s, (part .A f s).length = (part .B g s).length) :
    InversePair (A n) (B n) :=
  matchFibersOfFiniteIndices (fun p : Family .A n => f p.val)
    (fun p : Family .B n => g p.val) (index .A f) (index .B g) e

theorem byRank_key (f g : Permutation n → σ)
    (e : ∀ s, (part .A f s).length = (part .B g s).length) (p : A n) :
    g ((byRank f g e).forward p).val = f p.val :=
  matchFibersOfFiniteIndices_preservesKey (fun p : Family .A n => f p.val)
    (fun p : Family .B n => g p.val) (index .A f) (index .B g) e p

end Wilf

end

/- Bijections.lean -/
section

namespace Wilf
open History History.Geo

variable {n : Nat}

noncomputable def fullKey (m : Side) (p : Permutation n) : Word × Nat :=
  (trail p, weight m false 0 (word p))

theorem full_part (m : Side) (u : Word) (j : Nat) :
    part m (@fullKey n m) (u,j) = level n m false u (fun i => i = j) := by
  apply choose_congr
  intro p
  simp [fullKey,Good]

theorem full_sizes (n) (s) :
    (part .A (@fullKey n .A) s).length = (part .B (@fullKey n .B) s).length := by
  obtain ⟨u,j⟩ := s
  rw [full_part,full_part,level_equal]

noncomputable def full (n : Nat) : InversePair (A n) (B n) :=
  byRank _ _ (full_sizes n)

theorem full_trace (p : A n) :
    trail p.val = trail ((full n).forward p).val ∧
      (ActiveA p).length = (ActiveB ((full n).forward p)).length := by
  have e : fullKey .B ((full n).forward p).val = fullKey .A p.val :=
    byRank_key _ _ (full_sizes n) p
  have hh := Prod.mk.inj e.symm
  rw [activeA_label,activeB_label]
  exact ⟨hh.1,congrArg Nat.succ hh.2⟩

theorem treeRefinement (n : Nat) : TreeRefinement n := by
  refine ⟨(full n).forward,(full n).backward,(full n).left_inv,(full n).right_inv,?_⟩
  intro p
  obtain ⟨ht,hs⟩ := full_trace p
  exact ⟨hs,trail_descents ht,trail_records ht⟩

/- The complementary classes are matched within each trace.
Inside the restricted classes a component count is also required. -/
open Classical in
noncomputable def splitKey (p : Permutation n) : Word × Option Nat :=
  (trail p, if Clean p then some (skewComponentCount p) else none)

theorem split_some (m : Side) (u : Word) (j : Nat) :
    part m (@splitKey n) (u,some j) = level n m true u (fun i => i = j) := by
  apply choose_congr
  intro p
  have eq : weight m true 0 (word p) = skewComponentCount p := by
    cases m <;> exact (skew_label p).symm
  by_cases hc : Clean p <;> simp [splitKey,Good,hc,eq] <;> grind

theorem split_sum (m : Side) (u : Word) :
    (part m (@splitKey n) (u,none)).length + (level n m true u (fun _ => True)).length =
      (level n m false u (fun _ => True)).length := by
  classical
  unfold part level
  rw [← sum_one,← sum_one,← sum_one,sumOn.add]
  apply sumOn.congr
  intro p
  by_cases hc : Clean p <;> simp [splitKey,Good,hc]

theorem split_sizes (n : Nat) (s) :
    (part .A (@splitKey n) s).length = (part .B (@splitKey n) s).length := by
  obtain ⟨u,j⟩ := s
  cases j with
  | some j => rw [split_some,split_some,level_equal]
  | none =>
    have ha := split_sum (n := n) .A u
    rw [level_equal,level_equal,← split_sum] at ha
    exact Nat.add_right_cancel ha

noncomputable def extension (n : Nat) : InversePair (A n) (B n) :=
  byRank _ _ (split_sizes n)

theorem extension_key (p : A n) :
    splitKey p.val = splitKey ((extension n).forward p).val :=
  (byRank_key _ _ (split_sizes n) p).symm

theorem extension_trace (p : A n) :
    trail p.val = trail ((extension n).forward p).val :=
  congrArg Prod.fst (extension_key p)

theorem extension_clean (p : A n) :
    Clean p.val ↔ Clean ((extension n).forward p).val := by
  have h := congrArg Prod.snd (extension_key p)
  by_cases hp : Clean p.val <;> by_cases hq : Clean ((extension n).forward p).val <;>
    simp [splitKey,hp,hq] at h ⊢

theorem extension_skew (p : A n) (h : Clean p.val) :
    skewComponentCount p.val = skewComponentCount ((extension n).forward p).val := by
  have e := congrArg Prod.snd (extension_key p)
  simpa [splitKey,h,(extension_clean p).mp h] using e

noncomputable def restricted (n : Nat) : InversePair (A0 n) (B0 n) where
  forward p := ⟨(extension n).forward p.val,(extension_clean p.val).mp p.property⟩
  backward q := ⟨(extension n).backward q.val,by
    apply (extension_clean _).mpr
    rw [(extension n).right_inv]
    exact q.property⟩
  left_inv p := Subtype.ext ((extension n).left_inv p.val)
  right_inv q := Subtype.ext ((extension n).right_inv q.val)

theorem restrictedForestBijection (n : Nat) : RestrictedForestBijection n :=
  ⟨(restricted n).forward,(restricted n).backward,
    (restricted n).left_inv,(restricted n).right_inv,fun p => extension_skew p.val p.property⟩

theorem avoidanceExtension (n : Nat) : AvoidanceExtension n :=
  ⟨(restricted n).forward,(restricted n).backward,
    (extension n).forward,(extension n).backward,
    (restricted n).left_inv,(restricted n).right_inv,
    (extension n).left_inv,(extension n).right_inv,
    fun _ => rfl,extension_clean,fun p => extension_skew p.val p.property⟩

theorem preservingBijection (n : Nat) : PreservingBijection n :=
  ⟨(extension n).forward,(extension n).backward,
    (extension n).left_inv,(extension n).right_inv,extension_clean⟩

theorem baseline (n : Nat) : BaselinePublicationTheorems n :=
  ⟨treeRefinement n, restrictedForestBijection n, avoidanceExtension n⟩

/-- A single named inverse pair preserves both inverse statistics and
the avoidance bit, and preserves component counts on the avoiding part. -/
theorem jointExtension (n : Nat) :
    ∃ (f : A n → B n) (g : B n → A n),
      (∀ p, g (f p) = p) ∧ (∀ q, f (g q) = q) ∧
      ∀ p : A n,
        inverseDescents p.val = inverseDescents (f p).val ∧
        inverseLeftToRightMinima p.val = inverseLeftToRightMinima (f p).val ∧
        (Avoids p.val [3,1,4,2] ↔ Avoids (f p).val [3,1,4,2]) ∧
        (Avoids p.val [3,1,4,2] → skewComponentCount p.val = skewComponentCount (f p).val) :=
  ⟨(extension n).forward,(extension n).backward,
    (extension n).left_inv,(extension n).right_inv,fun p =>
    ⟨trail_descents (extension_trace p),trail_records (extension_trace p),
      extension_clean p,extension_skew p⟩⟩

end Wilf

end

/- Distributions.lean -/
section

namespace Wilf
open History History.Geo WilfBirchTrace

variable {n : Nat}

private theorem filter_bit {f g : Fin n → Bool}
    (h : (indices n).filter f = (indices n).filter g) (i : Fin n) :
    f i = g i := by
  have hi : i ∈ indices n := List.mem_ofFn.mpr ⟨i,rfl⟩
  have e : i ∈ (indices n).filter f ↔ i ∈ (indices n).filter g := by rw [h]
  simpa [List.mem_filter,hi] using e

/-- The marked word and the two lists of positions define exactly the
same partition, including the first position and the empty case. -/
theorem trail_iff (p q : Permutation n) :
    trail p = trail q ↔
    inverseDescents p = inverseDescents q ∧
    inverseLeftToRightMinima p = inverseLeftToRightMinima q := by
  refine ⟨fun h => ⟨trail_descents h,trail_records h⟩,?_⟩
  rintro ⟨hd,hr⟩
  have d : ∀ i, DescentBit p i = DescentBit q i := filter_bit hd
  have r : ∀ i, RecordBit p i = RecordBit q i := filter_bit hr
  apply congrArg List.ofFn
  funext i
  have he : enters p i = enters q i := by
    by_cases hi : i.val = 0
    · simp [enters,hi]
    · have hb : i.val - 1 + 1 < n := by omega
      simpa [enters,hi,DescentBit,inverseDescentBitBool,inverseDescentAt,position,hb]
        using d ⟨i.val-1,by omega⟩
  rw [stamp,stamp,he,record_bit,record_bit,r]

/-- The ordered fibre for two prescribed lists of inverse positions. -/
noncomputable def slice (d l : List (Fin n)) (P : Permutation n → Prop) :=
  chooseList (perms n) (fun p =>
    inverseDescents p = d ∧ inverseLeftToRightMinima p = l ∧ P p)

private theorem compare_slice (d l : List (Fin n)) (r : Bool) (P : Nat → Prop)
    (f g : Permutation n → Prop)
    (ha : ∀ p, f p ↔ Good .A r p ∧ P (weight .A r 0 (word p)))
    (hb : ∀ p, g p ↔ Good .B r p ∧ P (weight .B r 0 (word p))) :
    (slice d l f).length = (slice d l g).length := by
  by_cases h : ∃ p : Permutation n, inverseDescents p = d ∧ inverseLeftToRightMinima p = l
  · obtain ⟨p,rfl,rfl⟩ := h
    refine Eq.trans ?_ ((level_equal n r (trail p) P).trans ?_)
    · apply congrArg List.length
      apply choose_congr
      intro q
      rw [ha,trail_iff]
      grind
    · apply congrArg List.length
      apply choose_congr
      intro q
      rw [hb,trail_iff]
      grind
  · apply congrArg List.length
    apply choose_congr
    intro p
    exact ⟨fun e => False.elim (h ⟨p,e.1,e.2.1⟩),
      fun e => False.elim (h ⟨p,e.1,e.2.1⟩)⟩

/-- Both rows of Theorem 1 as literal equalities of finite counts.
Here k includes the zero gap in the first row. -/
theorem distributions (n : Nat) (d l : List (Fin n)) (k : Nat) :
    (slice d l (fun p => ∃ h : Main .A p, (ActiveA ⟨p,h⟩).length = k)).length =
    (slice d l (fun p => ∃ h : Main .B p, (ActiveB ⟨p,h⟩).length = k)).length ∧
    (slice d l (fun p => Main .A p ∧ Avoids p [3,1,4,2] ∧ skewComponentCount p = k)).length =
    (slice d l (fun p => Main .B p ∧ Avoids p [3,1,4,2] ∧ skewComponentCount p = k)).length := by
  constructor
  · apply compare_slice d l false (fun j => j + 1 = k)
    · intro p
      simp [Good,activeA_label]
    · intro p
      simp [Good,activeB_label]
  · apply compare_slice d l true (fun j => j = k)
    · intro p
      simp [Good,Clean,skew_label,and_assoc]
    · intro p
      have e : skewComponentCount p = weight .B true 0 (word p) := skew_label p
      simp [Good,Clean,e,and_assoc]

end Wilf

end

/- Result.lean -/
section

namespace Wilf

/-- The two maps used in this report, specified without intermediate
state, formal-series, trace or fibre definitions in the conclusion. -/
theorem result (n : Nat) :
    (∀ p : A n, (full n).backward ((full n).forward p) = p) ∧
    (∀ q : B n, (full n).forward ((full n).backward q) = q) ∧
    (∀ p : A n, let q := (full n).forward p
      (ActiveA p).length = (ActiveB q).length ∧
      inverseDescents p.val = inverseDescents q.val ∧
      inverseLeftToRightMinima p.val = inverseLeftToRightMinima q.val) ∧
    (∀ p : A n, (extension n).backward ((extension n).forward p) = p) ∧
    (∀ q : B n, (extension n).forward ((extension n).backward q) = q) ∧
    (∀ p : A n, let q := (extension n).forward p
      inverseDescents p.val = inverseDescents q.val ∧
      inverseLeftToRightMinima p.val = inverseLeftToRightMinima q.val ∧
      (Avoids p.val [3,1,4,2] ↔ Avoids q.val [3,1,4,2]) ∧
      (Avoids p.val [3,1,4,2] → skewComponentCount p.val = skewComponentCount q.val)) := by
  refine ⟨(full n).left_inv,(full n).right_inv,?_,
    (extension n).left_inv,(extension n).right_inv,?_⟩
  · intro p
    obtain ⟨ht,ha⟩ := full_trace p
    exact ⟨ha,trail_descents ht,trail_records ht⟩
  · intro p
    have ht := extension_trace p
    exact ⟨trail_descents ht,trail_records ht,extension_clean p,extension_skew p⟩

end Wilf

end

#check Wilf.distributions
#check Wilf.result
#print axioms Wilf.treeRefinement
#print axioms Wilf.restrictedForestBijection
#print axioms Wilf.avoidanceExtension
#print axioms Wilf.preservingBijection
#print axioms Wilf.baseline
#print axioms Wilf.jointExtension
#print axioms Wilf.distributions
#print axioms Wilf.result
