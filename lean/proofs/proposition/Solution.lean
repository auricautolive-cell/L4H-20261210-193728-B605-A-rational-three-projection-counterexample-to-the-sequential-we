import Target

open Matrix
open scoped ComplexOrder

private theorem witnessP1_projection : IsOrthProj witP1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [witP1, conjTranspose_apply, map_div₀]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [witP1, Matrix.mul_apply, Fin.sum_univ_three]

private theorem witnessP2_projection : IsOrthProj witP2 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [witP2, conjTranspose_apply, map_div₀]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [witP2, Matrix.mul_apply, Fin.sum_univ_three]

private theorem witnessP3_projection : IsOrthProj witP3 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [witP3, conjTranspose_apply, map_div₀]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [witP3, Matrix.mul_apply, Fin.sum_univ_three]

private theorem witnessDensity : IsDensity witRho := by
  have hdiag : witRho = diagonal (![0, 0, 1] : Fin 3 → ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [witRho, diagonal_apply]
  rw [hdiag]
  constructor
  · apply PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num
  · norm_num [trace, Fin.sum_univ_three]

private theorem witnessValue : muN witRho ![witP1, witP2, witP3] = -1 / 6 := by
  have hj : jordanMap witP3 1 = witP3 := by
    unfold jordanMap
    rw [mul_one, one_mul]
    module
  have hnest : nestedJordan ![witP1, witP2, witP3] =
      jordanMap witP1 (jordanMap witP2 witP3) := by
    simp [nestedJordan, List.ofFn_succ, hj]
  have htrace (A : Matrix (Fin 3) (Fin 3) ℂ) : (witRho * A).trace = A 2 2 := by
    norm_num [Matrix.trace, diag, Matrix.mul_apply, witRho, Fin.sum_univ_three]
  unfold muN
  rw [hnest, htrace]
  have hentry : jordanMap witP1 (jordanMap witP2 witP3) 2 2 = (-1 / 6 : ℂ) := by
    norm_num [jordanMap, Matrix.mul_apply, Fin.sum_univ_three, witP1, witP2, witP3,
      Matrix.smul_apply, Matrix.add_apply]
  rw [hentry]
  norm_num [Complex.div_re, Complex.normSq_apply]

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨witnessP1_projection, witnessP2_projection, witnessP3_projection, witnessDensity,
    witnessValue, ?_⟩
  rw [witnessValue]
  norm_num
