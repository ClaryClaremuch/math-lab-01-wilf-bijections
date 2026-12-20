import Normalize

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
