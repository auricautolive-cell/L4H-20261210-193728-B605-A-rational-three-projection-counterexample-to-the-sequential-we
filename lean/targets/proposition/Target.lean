import Mathlib

open scoped ComplexOrder

-- Source eq. (quantity): J_P(X) = (PX + XP)/2.
noncomputable def jordanMap {d : ℕ} (P X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (1 / 2 : ℂ) • (P * X + X * P)

-- Source eq. (quantity): X_1 = J_{P_1}(... J_{P_n}(I)), using J_{P_n}(I) = P_n.
noncomputable def nestedJordan {d n : ℕ} (P : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (List.ofFn P).foldr jordanMap 1

-- μ_n = Tr(ρ X_1).
noncomputable def muN {d n : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ)
    (P : Fin n → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (Matrix.trace (ρ * nestedJordan P)).re

def IsOrthProj {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P

def IsDensity {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

-- Source Section 3: the rational witness on ℂ^3.
noncomputable def witP1 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1 / 3, 1 / 3, -1 / 3; 1 / 3, 1 / 3, -1 / 3; -1 / 3, -1 / 3, 1 / 3]

noncomputable def witP2 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, 1 / 2, 1 / 2; 0, 1 / 2, 1 / 2]

noncomputable def witP3 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1 / 2, 0, 1 / 2; 0, 1, 0; 1 / 2, 0, 1 / 2]

-- ρ = e_3 e_3^*, ψ = e_3 = (0,0,1)ᵀ.
noncomputable def witRho : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0; 0, 0, 0; 0, 0, 1]

def wishpool_target_prop : Prop :=
  IsOrthProj witP1 ∧ IsOrthProj witP2 ∧ IsOrthProj witP3 ∧ IsDensity witRho ∧
  muN witRho ![witP1, witP2, witP3] = -1 / 6 ∧
  muN witRho ![witP1, witP2, witP3] < -1 / 8
