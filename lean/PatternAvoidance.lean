import Std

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

#print axioms contains3142_iff
#print axioms contains2143_iff
#print axioms contains246135_iff
#print axioms contains2413_iff
#print axioms insert_max_3142_iff
#print axioms insert_max_2143_iff
#print axioms insert_max_246135_iff
#print axioms insert_max_2413_iff
#print axioms skew_cut_preserves_3142_avoidance
#print axioms bottom_cut_iff_skew_cut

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

#print axioms insertPermutationValues
#print axioms insertPermutationInverse
#print axioms insertPermutation
#print axioms insertPermutation_read
#print axioms insertPermutation_has3142_iff
#print axioms insertPermutation_has2143_iff
#print axioms insertPermutation_has246135_iff
#print axioms insertPermutation_has2413_iff
#print axioms insertPermutation_avoids3142_iff
#print axioms insertPermutation_avoids2143_iff
#print axioms insertPermutation_avoids246135_iff
#print axioms insertPermutation_avoidsA_iff
#print axioms insertPermutation_avoidsB_iff
#print axioms bottom_cut_permutation_iff_skew_cut

end Wilf
