import Run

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
