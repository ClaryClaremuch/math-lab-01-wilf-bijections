import Plain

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
