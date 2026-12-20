import Gaps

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
