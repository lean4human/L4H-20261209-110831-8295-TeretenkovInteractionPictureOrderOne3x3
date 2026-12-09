import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.Exponential

open MeasureTheory Set
open scoped Matrix Matrix.Norms.Elementwise

abbrev TeretenkovMatrix := Matrix (Fin 3) (Fin 3) ℂ

@[instance_reducible, local instance]
private noncomputable def teretenkovMatrixContinuousENorm : ContinuousENorm TeretenkovMatrix :=
  inferInstanceAs (ContinuousENorm (Fin 3 → Fin 3 → ℂ))

noncomputable def teretenkovCoupling (D L : TeretenkovMatrix) (s : ℝ) : TeretenkovMatrix :=
  NormedSpace.exp ((-s : ℂ) • D) * L * NormedSpace.exp ((s : ℂ) • D)

/-- Order-one past integrability for the interaction-picture coupling. -/
def teretenkovHyp (P D L : TeretenkovMatrix) : Prop :=
  P * P = P ∧ D * P = P * D ∧ P * L * P = 0 ∧
  (∀ t : ℝ, 0 ≤ t → IntegrableOn (fun s => P * teretenkovCoupling D L s * P) (Iic t)) ∧
  (∀ s₁ : ℝ, IntegrableOn
    (fun s₂ => P * teretenkovCoupling D L s₁ * teretenkovCoupling D L s₂ * P) (Iic s₁)) ∧
  (∀ t : ℝ, 0 ≤ t → IntegrableOn (fun s₁ => ∫ s₂ in Iic s₁,
    P * teretenkovCoupling D L s₁ * teretenkovCoupling D L s₂ * P) (Iic t))

/-- The first question of Teretenkov's Problem 29 for complex 3×3 matrices at n = 1.
The coefficient matrices act on the range of P and vanish on its kernel. -/
def wishpool_target_prop : Prop :=
  ∀ P D L : TeretenkovMatrix, teretenkovHyp P D L →
    ∃ (m : ℕ) (R G : Fin m → TeretenkovMatrix),
      (∀ j : Fin m, P * R j * P = R j ∧ P * G j * P = G j) ∧
      ∀ t : ℝ, 0 < t → ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
        ∀ l : ℝ, 0 < l → l < δ →
          ‖P * NormedSpace.exp ((-(t / l ^ 2) : ℂ) • D) *
            NormedSpace.exp (((t / l ^ 2) : ℂ) • (D + (l : ℂ) • L)) * P -
            NormedSpace.exp ((t : ℂ) • ∑ j : Fin m, ((l : ℂ) ^ (j : ℕ)) • G j) *
              ∑ j : Fin m, ((l : ℂ) ^ (j : ℕ)) • R j‖ ≤ C * l ^ 4
