/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLayerShape

/-! # Solving simultaneously for zero momentum and a prescribed current -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched


/-- The radial moments needed for the three occupied populations.
The tritons have no dipole, so their unweighted second moment
is unnecessary. The last entry sums the fourth moments with
the three abundance weights. -/
structure Moments where
  AD : ℝ
  AE : ℝ
  RD : ℝ
  RT : ℝ
  RE : ℝ
  Q : ℝ
  ad : 0 < AD
  ae : 0 < AE
  rd : 0 < RD
  rt : 0 < RT
  re : 0 < RE
  quad : 0 < Q

namespace Moments

variable (k : Moments)

def total := (k.RD + k.RT) / 2 + k.RE

def determinant := k.AE * k.RD + k.AD * k.RE

theorem total_pos : 0 < k.total :=
  add_pos (half_pos (add_pos k.rd k.rt)) k.re

theorem invertible : 0 < k.determinant :=
  add_pos (mul_pos k.ae k.rd) (mul_pos k.ad k.re)

/-- Density, including the small correction to the trace. -/
def count (l P : ℝ) := P / (l^2 * k.total)

/-- Dipoles are additive coefficients in the angular density. -/
def deuteron (q l : ℝ) (J : Space) := (2*k.AE/(q*l*k.determinant)) • J

def electron (q l : ℝ) (J : Space) := (-k.AD/(q*l*k.determinant)) • J

theorem rest (q l : ℝ) (J X : Space) :
    l * (k.AD * ⟪k.deuteron q l J,X⟫/2 + k.AE * ⟪k.electron q l J,X⟫) = 0 := by
  rw [deuteron,electron,real_inner_smul_left,real_inner_smul_left]
  ring

theorem current {q l : ℝ} (hq : 0 < q) (hl : 0 < l) (J X : Space) :
    q*l * (k.RD * ⟪k.deuteron q l J,X⟫/2 - k.RE * ⟪k.electron q l J,X⟫) = ⟪J,X⟫ := by
  have := k.invertible
  rw [deuteron,electron,real_inner_smul_left,real_inner_smul_left]
  field_simp
  unfold determinant
  ring

variable {ι : Type} [Fintype ι] (c : ι → ℝ) (b : ι → Space)

/-- Divide the prescribed traceless polynomial by its radial moment. -/
def adjust (l : ℝ) (i : ι) := c i / (l^2 * k.Q)

theorem adjusted (l : ℝ) (X : Space) :
    tensor (k.adjust c l) b X = tensor c b X / (l^2 * k.Q) := by
  rw [tensor,tensor,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => div_mul_eq_mul_div ..

theorem stress {l : ℝ} (hl : 0 < l) (P : ℝ) (X : Space) :
    l^2 * (k.count l P * k.total * ‖X‖^2 + k.Q * tensor (k.adjust c l) b X) =
      P*‖X‖^2 + tensor c b X := by
  have := k.total_pos
  have := k.quad
  rw [count,adjusted]
  field_simp

end Moments

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
