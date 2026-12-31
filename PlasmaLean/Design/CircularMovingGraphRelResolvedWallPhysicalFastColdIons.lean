/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdNumbers

/-! # Fuel support for the anisotropic stress -/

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

theorem deuterium_radius (z : Zone a c N) (p : Space)
    (h : (calibrated z).D.packet.f p ≠ 0) : ‖p‖ ≤ 27500 := by
  apply packet_radius _ (by norm_num) (cold_deuterium z) _ _ h
  change (200:ℝ) * (2 * Collision.D + 200) ≤ 27500^2
  norm_num [Collision.D,restEnergy,Bosch.D]

theorem tritium_radius (z : Zone a c N) (p : Space)
    (h : (calibrated z).T.packet.f p ≠ 0) : ‖p‖ ≤ 33600 := by
  apply packet_radius _ (by norm_num) (cold_tritium z) _ _ h
  change (200:ℝ) * (2 * Collision.T + 200) ≤ 33600^2
  norm_num [Collision.T,restEnergy,Bosch.Tm]

theorem ElectronRadius.fuel_term (r : ElectronRadius z R) (a : 0 < q)
    (p : l ∈ Ioc (0:ℝ) 1) (e : 0 ≤ P)
    (h : 2*R*(l*‖j‖) ≤ q*P) (u : Space) (f : (calibrated z).D.packet.f u ≠ 0) :
    let k := (calibrated z).moments l
    |⟪k.deuteron q l j,u⟫| ≤ 0.25 * k.count l P := by
  intro k
  have m := current_moments z (Ioc_subset_Icc_self p)
  have i : 100 ≤ R := r.1
  have x : |2*k.AE| * ‖u‖ ≤ (R/4) * k.AD := by
    rw [abs_of_pos (mul_pos zero_lt_two k.ae)]
    refine (mul_le_mul_of_nonneg_left (deuterium_radius z u f) (mul_pos zero_lt_two k.ae).le
      ).trans (m.2.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) k.ad.le
  have y : 2*(R/4)*(l*‖(4:ℝ) • j‖) ≤ q*P := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    linarith only [h]
  have w := dipole_allowance k a p.1 (by positivity) y (moment_ratios z (Ioc_subset_Icc_self p)).1 x
  rw [smul_comm,real_inner_smul_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)] at w
  rw [Moments.deuteron]
  linarith only [w,k.count_nonneg e l]

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
