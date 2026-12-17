import OMAStatements.S_mo_418163

open OMA.S_mo_418163 Finset

theorem OMA.solution : type_of% @OMA.S_mo_418163.main := by
  intro k hk
  let N := 2 ^ (2 * k)
  let S := range N
  let T := (S.erase 1).erase 2
  have h8 : 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hb : 8 ≤ N := Nat.pow_le_pow_right (by decide) (by omega : 3 ≤ 2*k)
  have zero (n : ℕ) (hn : n ≤ 2) : H k n = 0 := by
    simp [H, Nat.div_eq_of_lt (show n ^ 2 < 2 ^ k by nlinarith)]
  let I := S.image (H k)
  have covers : I ⊆ T.image (H k) := by
    rintro y hy
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
    by_cases hnT : n ∈ T
    · exact mem_image_of_mem _ hnT
    · have hs : n ≤ 2 := by simp [T, hn] at hnT; omega
      refine mem_image.mpr ⟨0, by simp [T, S, show 0 < N by omega], ?_⟩
      rw [zero 0 (by decide), zero n hs]
  have hT : T.card + 2 = N := by
    rw [T, card_erase_of_mem (by simp [S, show 2 < N by omega]),
      card_erase_of_mem (mem_range.mpr (by omega)), card_range]
    omega
  have hi : I.card ≤ T.card := (card_le_card covers).trans card_image_le
  have hI : I ⊆ S := image_subset_iff.mpr fun n _ => mem_range.mpr (Nat.mod_lt _ (by omega))
  have hout := card_sdiff_add_card_eq_card hI
  rw [card_range] at hout
  obtain ⟨a, ha, b, hb', hab⟩ := one_lt_card.mp (show 1 < (S \ I).card by omega)
  simp only [mem_sdiff, S, mem_range, I, mem_image, not_exists, not_and] at ha hb'
  exact ⟨a, b, ha.1, hb'.1, hab, fun n hn => ⟨ha.2 n hn, hb'.2 n hn⟩⟩
