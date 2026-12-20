import Cuts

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
