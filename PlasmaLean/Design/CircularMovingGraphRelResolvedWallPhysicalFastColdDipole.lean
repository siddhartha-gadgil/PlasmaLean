/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCoefficients
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCuts

/-! # A dimensioned dipole allowance for the actual momentum packets -/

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

/-- The current consumes at most 95 percent of the isotropic term.
The estimate is uniform down to arbitrarily cold positive scales. -/
theorem dipole_allowance (k : Moments) (a : 0 < q) (p : 0 < l) (r : 0 ≤ R)
    (h : 2*R*(l*‖j‖) ≤ q*P) (t : k.total ≤ 1.89 * k.RE)
    {w : ℝ} {u : Space} (b : |w| * ‖u‖ ≤ R*k.AD) :
    |⟪(w/(q*l*k.determinant)) • j,u⟫| ≤ 0.95 * k.count l P := by
  have ad := k.ad
  have re := k.re
  have c := k.total_pos
  have d := k.invertible
  rw [real_inner_smul_left,abs_mul,abs_div,abs_of_pos (mul_pos (mul_pos a p) d),Moments.count]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm j u) (by positivity)).trans ?_
  have i : k.total * (|w| * ‖u‖) ≤ 1.9 * R * k.determinant := by
    have x := mul_le_mul t b (by positivity) (by positivity)
    have y := mul_le_mul_of_nonneg_left
      (show k.AD*k.RE ≤ k.determinant from le_add_of_nonneg_left (mul_pos k.ae k.rd).le)
      (show 0 ≤ 1.9 * R from by positivity)
    linarith only [x,y,mul_nonneg r (mul_pos ad re).le]
  have x := mul_le_mul_of_nonneg_right i (show 0 ≤ l*‖j‖ from by positivity)
  have y := mul_le_mul_of_nonneg_left h d.le
  field_simp
  linarith only [x,y]

theorem ElectronRadius.dipoles (r : ElectronRadius z R) (a : 0 < q)
    (p : l ∈ Ioc (0:ℝ) 1) (h : 2*R*(l*‖j‖) ≤ q*P) (u : Space) :
    let m := calibrated z
    let k := m.moments l
    (m.D.packet.f u ≠ 0 → |⟪k.deuteron q l j,u⟫| ≤ 0.95 * k.count l P) ∧
    (m.E.packet.f u ≠ 0 → |⟪k.electron q l j,u⟫| ≤ 0.95 * k.count l P) := by
  intro m k
  have i : 0 ≤ R := (by norm_num : (0:ℝ) ≤ 100).trans r.1
  obtain ⟨b,d⟩ := moment_ratios z (Ioc_subset_Icc_self p)
  have y := k.ae
  constructor
  · intro f
    apply dipole_allowance k a p.1 i h b
    rw [abs_of_pos (mul_pos zero_lt_two y)]
    exact (mul_le_mul_of_nonneg_left (radius_fuel z u f) (mul_pos zero_lt_two y).le).trans
      (d.trans (mul_le_mul_of_nonneg_right r.1 k.ad.le))
  intro f
  apply dipole_allowance k a p.1 i h b
  rw [abs_neg,abs_of_pos k.ad,mul_comm]
  exact mul_le_mul_of_nonneg_right (r.2 _ f) k.ad.le

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
