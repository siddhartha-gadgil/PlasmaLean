/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumScore

/-! # Geometry of the two polarization rays -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure


namespace Helium

open LaunchStress
open Bath (Direction)
open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open Rel.Collision (Incident)

variable {p q j e l : Space} {κ : ℝ} {f : ℝ → ℝ}
  {D T g : Space → ℝ} {P : Parameters} {u : Cell}

namespace Axis

/-- A single Householder reflection exchanges the two probe rays. -/
theorem exchange {u v : Space} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ R : Space ≃ₗᵢ[ℝ] Space, R u = (‖u‖ / ‖v‖) • v ∧ R v = (‖v‖ / ‖u‖) • u := by
  let t := ‖u‖ / ‖v‖
  have h : ‖u‖ = ‖t • v‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by unfold t; positivity),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
  let R := (ℝ ∙ (u - t • v))ᗮ.reflection
  have m : R u = t • v := Submodule.reflection_sub h
  have b : t • R v = u := by rw [← map_smul,← m]; exact Submodule.reflection_reflection _ _
  refine ⟨R,m,?_⟩
  conv => rhs; arg 2; rw [← b]
  rw [smul_smul,show ‖v‖ / ‖u‖ * t = 1 by
    unfold t
    exact div_mul_div_cancel₀ (norm_ne_zero_iff.mpr hu) |>.trans (div_self (norm_ne_zero_iff.mpr hv)),
    one_smul]

/-- Push a unit-bound probe toward the detector, reserving half its component
along the local current for the strict inequality. -/
def probe (j e : Space) (κ : ℝ) := ‖j‖ • e - (κ/2) • j

theorem separation (k : κ ∈ Ioc (0:ℝ) 1) (unit : ‖e‖ = 1)
    (proj : κ*‖j‖ ≤ ⟪j,e⟫) :
    (1+κ/24) * ‖j - probe j e κ‖^2 ≤ ‖j + probe j e κ‖^2 := by
  have u : ⟪j,probe j e κ⟫ ≥ κ/2 * ‖j‖^2 := by
    rw [probe,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    linarith only [mul_le_mul_of_nonneg_left proj (norm_nonneg j)]
  have p : ‖j - probe j e κ‖ ≤ 3 * ‖j‖ := by
    refine (norm_sub_le ..).trans ?_
    have hh := norm_sub_le (‖j‖ • e) ((κ/2) • j)
    rw [probe]
    refine (add_le_add le_rfl hh).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _),unit,
      Real.norm_of_nonneg (by linarith [k.1] : 0 ≤ κ/2)]
    linarith only [mul_le_mul_of_nonneg_right k.2 (norm_nonneg j),norm_nonneg j]
  have m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) p 2) k.1.le
  rw [norm_sub_sq_real] at m
  rw [norm_sub_sq_real,norm_add_sq_real]
  linarith only [u,m,mul_nonneg k.1.le (sq_nonneg ‖j‖)]

end Axis

end Helium

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
