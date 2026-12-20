import Words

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

#print axioms Wilf.activeA_label
#print axioms Wilf.activeB_label
#print axioms Wilf.skew_label
