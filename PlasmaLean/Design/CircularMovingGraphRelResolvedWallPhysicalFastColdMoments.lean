/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCurrent

/-! # Controlling the dipole coefficients by single-species moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual

variable {m : Matched.Seed} {B : ℝ}

/-- The same kinetic energy support controls the unscaled radial moment,
and the pressures at any colder rescaling. -/
theorem moment_bounds (m : Matched.Seed) (e : l ∈ Icc (0:ℝ) 1)
    (k : ∀ᵐ u ∂m.law, shellK m.mass u ≤ B) :
    Layer.R m.law m.mass 1 ≤ Layer.R m.law m.mass l ∧
    m.mass * Layer.R m.law m.mass l ≤ Layer.A m.law ∧
    Layer.A m.law ≤ (m.mass+B)*Layer.R m.law m.mass l := by
  let _ := m.prob
  have p := m.mass_pos
  let H (s : ℝ) (x : Space) := Collision.H m.mass (s • x)
  have h (s : ℝ) (x : Space) : 0 < H s x := by unfold H Collision.H; positivity
  have g (s : ℝ) : Integrable (fun x => ‖x‖^2 / H s x) m.law := by
    apply m.radial.integrable
    exact Continuous.div₀ (by fun_prop) (by unfold H Collision.H; fun_prop) (fun u => (h s u).ne')
  have j : Integrable (fun x => ‖x‖^2) m.law := m.radial.integrable (by fun_prop)
  have i (x : Space) : H l x ≤ H 1 x := by
    apply Real.sqrt_le_sqrt
    rw [one_smul,norm_smul,Real.norm_of_nonneg e.1]
    exact add_le_add le_rfl (pow_le_pow_left₀ (mul_nonneg e.1 (norm_nonneg x))
      (mul_le_of_le_one_left (norm_nonneg _) e.2) _)
  have o : ∀ᵐ x ∂m.law, ‖x‖^2 ≤ (m.mass+B) * (‖x‖^2 / H l x) := by
    filter_upwards [k] with x hx
    have a : H 1 x ≤ m.mass+B := by
      unfold H Collision.H
      rw [one_smul]
      unfold shellK at hx
      linarith
    rw [← mul_div_assoc,le_div_iff₀ (h l x),mul_comm (m.mass+B)]
    exact mul_le_mul_of_nonneg_left ((i x).trans a) (sq_nonneg _)
  have b (x : Space) : m.mass * (‖x‖^2 / H l x) ≤ ‖x‖^2 := by
    rw [← mul_div_assoc,div_le_iff₀ (h l x),mul_comm m.mass]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (Real.sqrt_sq p.le).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  rw [R_eq,R_eq,A_eq]
  refine ⟨div_le_div_of_nonneg_right (integral_mono (g 1) (g l)
    (fun x => div_le_div_of_nonneg_left (sq_nonneg _) (h l x) (i x))) (by norm_num),?_,?_⟩
  · rw [← mul_div_assoc,← integral_const_mul]
    exact div_le_div_of_nonneg_right (integral_mono ((g l).const_mul _) j b) (by norm_num)
  rw [← mul_div_assoc,← integral_const_mul]
  exact div_le_div_of_nonneg_right (integral_mono_ae j ((g l).const_mul _) o) (by norm_num)

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
