/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTailRadius

/-! # Momentum support after all angular and thermal changes at launch -/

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
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier

open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic
namespace WallTail
open Occupation.Variable Orbit
variable {W D : Set Space} {s : SI.System W} {i : Fin 4} {P : Measure Book}

variable {τ β c : ℝ} {v : Device τ β}

theorem packet_off {μ : Measure Space} (A : Packet μ) {r : ℝ}
    (h : ∀ᵐ u ∂μ, ‖u‖ ≤ r) {p : Space} (e : r < ‖p‖) : A.f p = 0 := by
  let f := fun x : Space => max (‖x‖ - r) 0
  have cf : Continuous f := by unfold f; fun_prop
  have z : (∫ u, A.f u * f u) = 0 := by
    rw [A.eval _ cf.measurable]
    apply integral_eq_zero_of_ae
    exact h.mono fun _ w => max_eq_right (sub_nonpos.mpr w)
  by_contra j
  exact (integral_pos_of_integrable_nonneg_ne_zero (μ:=volume) (A.c.mul cf)
    ((A.c.mul cf).integrable_of_hasCompactSupport A.k.mul_right)
    (fun x => mul_nonneg (A.p x) (le_max_right _ _))
    (mul_ne_zero j (ne_of_gt ((sub_pos.mpr e).trans_le (le_max_left _ _))))).ne' z

theorem initial_profile (x : Zone v.a c 1) (j : PulseSpecies) :
    ∀ᵐ p ∂initialLaw x (position j).castSucc.castSucc, ‖p‖ ≤ radius (position j) := by
  have h : (0:ℝ) ∈ I := by norm_num [I]
  have f := momentum_radius x j 0 h
  rw [Gross.phase_eq x _ h,ae_iff,smul_apply,smul_eq_mul] at f
  have q : ∀ᵐ p ∂SI.population x h (position j), ‖p‖ ≤ momentumRadius j :=
    ae_iff.mpr ((mul_eq_zero.mp f).resolve_left (by positivity))
  cases j
  · exact q
  · exact q
  · change ∀ᵐ p ∂x.electronFlow 0, ‖p‖ ≤ 190
    rw [x.electronFlow_eq h]
    exact q

theorem scaled {p : Space} {l r : ℝ} (u : l ∈ Ioc (0:ℝ) 1) (v : r < ‖p‖) :
    r < ‖l⁻¹ • p‖ := by
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr u.1.le)]
  exact v.trans_le (le_mul_of_one_le_left (norm_nonneg _) (one_le_inv₀ u.1 |>.mpr u.2))

/-- Modulation leaves the support unchanged and the momentum scale at
launch never exceeds one, including the near-vacuum regime. -/
theorem profile_off (x : Zone v.a c 1) (i : Fin 4) {l : ℝ} (u : l ∈ Ioc (0:ℝ) 1)
    (q P₀ : ℝ) (J : Space) (S : Space →ₗ[ℝ] Space) {p : Space} (m : radius i < ‖p‖) :
    ((calibrated x).profile q l P₀ J S).val (i.castSucc.castSucc,p) = 0 := by
  have k (j : PulseSpecies) (e : radius (position j) < ‖p‖) :=
    packet_off (packets x (position j).castSucc.castSucc) (initial_profile x j) (scaled u e)
  fin_cases i
  · have d : (calibrated x).D.packet.f (l⁻¹ • p) = 0 := by
      exact mul_eq_zero_of_right _ (k .deuterium m)
    simp [Densities.val,Mixture.profile,Mixture.modulate,Layer.density,d]
  · have t : (calibrated x).T.packet.f (l⁻¹ • p) = 0 := by
      exact mul_eq_zero_of_right _ (k .tritium m)
    simp [Densities.val,Mixture.profile,Mixture.modulate,Layer.density,t]
  · have e : (calibrated x).E.packet.f (l⁻¹ • p) = 0 := by
      exact mul_eq_zero_of_right _ (k .electron m)
    simp [Densities.val,Mixture.profile,Mixture.modulate,Layer.density,e]
  · rfl

end WallTail
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
