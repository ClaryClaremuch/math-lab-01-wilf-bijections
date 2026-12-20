import Words
import TracePointwise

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

#print axioms Wilf.trail_grow
#print axioms Wilf.trail_descents
#print axioms Wilf.trail_records
