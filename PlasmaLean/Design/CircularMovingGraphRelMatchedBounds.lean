/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMoments

/-! # Nonnegative angular densities through the edge of the gas -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched


namespace Moments

variable (k : Moments) {P R l q : ℝ} {J : Space}

/-- The factor `l` in front of the current permits a cold tail
at an outer vacuum edge. -/
def Allows (q l P R : ℝ) (J : Space) : Prop :=
  4*R*(2*k.AE+k.AD)*k.total*(l*‖J‖) ≤ P*q*k.determinant

theorem count_nonneg (p : 0 ≤ P) (l : ℝ) : 0 ≤ k.count l P :=
  div_nonneg p (mul_nonneg (sq_nonneg _) k.total_pos.le)

theorem dipoles (hq : 0 < q) (hl : 0 < l) (w : k.Allows q l P R J)
    {u : Space} (s : ‖u‖ ≤ R) :
    |⟪k.deuteron q l J,u⟫| ≤ k.count l P/4 ∧
    |⟪k.electron q l J,u⟫| ≤ k.count l P/4 := by
  have da := k.ad
  have ea := k.ae
  have tot := k.total_pos
  have det := k.invertible
  have pr := (norm_nonneg u).trans s
  have b : (2*k.AE+k.AD)/(q*l*k.determinant) * (‖J‖*R) ≤ k.count l P/4 := by
    unfold Allows at w
    unfold count
    field_simp
    linarith
  have h := (abs_real_inner_le_norm J u).trans
    (mul_le_mul_of_nonneg_left s (norm_nonneg J))
  rw [deuteron,electron,real_inner_smul_left,real_inner_smul_left,abs_mul,abs_mul,
    abs_of_pos (by positivity : 0 < 2*k.AE/(q*l*k.determinant)),abs_div,abs_neg,
    abs_of_pos da,abs_of_pos (by positivity : 0 < q*l*k.determinant)]
  constructor
  · refine le_trans ?_ b
    exact mul_le_mul (div_le_div_of_nonneg_right (le_add_of_nonneg_right da.le)
      (by positivity)) h (abs_nonneg _) (by positivity)
  refine le_trans ?_ b
  exact mul_le_mul (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity))
    (by positivity)) h (abs_nonneg _) (by positivity)

variable {ι : Type} [Fintype ι] (c : ι → ℝ) (b : ι → Space)

/-- A relative bound on the anisotropic pressure. -/
def Small (P R : ℝ) : Prop :=
  ∀ u : Space, ‖u‖ ≤ R → 4*k.total*|tensor c b u| ≤ P*k.Q

theorem quadratic (hl : 0 < l) (e : k.Small c b P R)
    {u : Space} (s : ‖u‖ ≤ R) :
    |tensor (k.adjust c l) b u| ≤ k.count l P/4 := by
  have tot := k.total_pos
  have g := k.quad
  rw [adjusted,abs_div,abs_of_pos (by positivity : 0 < l^2*k.Q),count]
  field_simp
  linarith [e u s]

end Moments

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
