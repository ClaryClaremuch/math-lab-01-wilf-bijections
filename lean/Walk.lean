import Series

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
