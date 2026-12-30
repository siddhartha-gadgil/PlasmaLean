/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailDrive

/-! # The magnetic launch drift leaves the radial multiplier stationary -/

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

variable (d : BalancedPulse b W S w Λ L F hi rate)

def line (z : Species.Phase) (D : Space × Space) (r : ℝ) :=
  (z.1 + r • D.1, z.2.1, z.2.2 + r • D.2)

theorem line_derivative (z : Species.Phase) (D : Space × Space)
    {f : Species.Phase → ℝ} (h : TestProfile f) :
    HasDerivAt (fun r : ℝ => f (line z D r)) (Angular.derivative f z D) 0 := by
  let l := fun r : ℝ => (z.1 + r • D.1,z.2.2 + r • D.2)
  have a : HasDerivAt l D 0 := by
    simpa only [one_smul] using
      ((((hasDerivAt_id' (0:ℝ)).smul_const D.1).const_add z.1).prodMk
        (((hasDerivAt_id' (0:ℝ)).smul_const D.2).const_add z.2.2))
  have i := (h.smooth z.2.1).differentiable (by simp) (l 0)
  have q := i.hasFDerivAt.comp_hasDerivAt _ a
  rw [show l 0 = (z.1,z.2.2) by simp [l] ] at q
  exact q

theorem orthogonal (z : Species.Phase) (e : ℝ) (H : Space → Space) :
    ⟪z.2.2,(Angular.drift e 0 H z).2⟫ = 0 := by
  simp only [Angular.drift,Pi.zero_apply,zero_add,real_inner_smul_right]
  have h := Fields.inner_cross_left_self (Average.V (masses z.2.1) z.2.2) (H z.1)
  have j := (inv_pos.mpr (Rel.Collision.H_pos (masses_pos z.2.1) z.2.2)).ne'
  rw [Average.V,real_inner_smul_left] at h
  exact mul_eq_zero_of_right _ ((mul_eq_zero.mp h).resolve_left j)

theorem factor_derivative {p D : Space} (a : p ≠ 0) (n : ⟪p,D⟫ = 0) (s : ℝ) :
    HasDerivAt (fun r : ℝ => Real.exp (-(6/‖p+r • D‖^3)*s)) 0 0 := by
  have y : HasDerivAt (fun r : ℝ => p+r • D) D 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const D).const_add p)
  have z := norm_ne_zero_iff.mpr a
  have x : HasDerivAt (fun r : ℝ => ‖p+r • D‖) 0 0 := by
    simpa only [zero_smul,add_zero,n,mul_zero,zero_div,Real.sqrt_sq (norm_nonneg _)] using
      y.norm_sq.sqrt (by simpa only [zero_smul,add_zero] using pow_ne_zero 2 z)
  have e := (x.pow 3).inv (by simpa using pow_ne_zero 3 z)
  simpa only [Pi.neg_apply,Pi.inv_apply,Pi.pow_apply,div_eq_mul_inv,mul_zero,neg_zero,zero_mul] using
    (((e.const_mul 6).neg).mul_const s).exp

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
