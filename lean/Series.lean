import Std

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
