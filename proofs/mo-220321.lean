import OMAStatements.S_mo_220321

open OMA.S_mo_220321 Finset

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_220321.main) := by
  intro h
  obtain ⟨M, hM⟩ := h (1 / 2) (by norm_num)
  cases M with
  | zero =>
    obtain ⟨g, _⟩ := hM 1 univ (by
      intro A hA
      have he : A = univ := eq_univ_of_card A (by
        have := hA.card_pos
        have := card_le_univ A
        simp at *
        omega)
      subst A
      have hc : (proj (univ : Finset (Fin 1 → Bool)) univ).card = 2 := by decide
      rw [hc]
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (show (1 / 2 : ℝ) < 1 by norm_num))
    exact (g 0).elim0
  | succ M =>
    obtain ⟨g, hg⟩ := hM 0 ∅ (by rintro A ⟨i, _⟩; exact i.elim0)
    simpa [proj] using hg 0
