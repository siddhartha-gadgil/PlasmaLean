/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTrialGreen
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureStrong

/-! # Testing a tritium dipole against the relativistic current -/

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


variable {X : ℝ → Species.Phase → ℝ}

namespace Dipole

def electricMap : Space →L[ℝ] Fiber where
  toFun := Species.electric
  map_add' := by
    intro x y
    ext i
    fin_cases i <;> simp [Species.electric]
  map_smul' := by
    intro a x
    ext i
    fin_cases i <;> simp [Species.electric,Complex.real_smul]
  cont := Species.electric_cont

theorem weight_inner (Y : Fiber) (q : ℝ) (p : Space) :
    ⟪Y,Species.weight masses (charges q) (1,p)⟫ =
    charges q 1 * (Collision.H (masses 1) p)⁻¹ *
      ⟪p,electricMap.adjoint Y⟫ := by
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪Y,charges q 1 • electricMap ((Collision.H (masses 1) p)⁻¹ • p)⟫ = _
  rw [map_smul,real_inner_smul_right,real_inner_smul_right,real_inner_comm,mul_assoc]

theorem continuous_dipole {f w : Space → ℝ}
    (L : ℝ) (E : Space) (mw : Continuous w) (rad : IsRadialWeight w)
    (a : ContDiff ℝ 2 f) :
    (∫ p in closedBall (0:Space) L, w p * ⟪p,E⟫ *
      (Bath.AngleTest.lap f p + 2 * f p)) = 0 := by
  let D := closedBall (0:Space) L
  obtain ⟨Y,b⟩ := (isCompact_closedBall (0:Space) L).exists_bound_of_continuousOn
    mw.continuousOn
  have e : IsRadialWeight (D.indicator w) := by
    intro g p
    simp [D,Set.indicator,g.norm_map,rad g]
  have u : ∀ p, ‖D.indicator w p‖ ≤ max Y 0 := by
    intro p
    by_cases j : p ∈ D
    · rw [indicator_of_mem j]
      exact (b p j).trans (le_max_left ..)
    rw [indicator_of_notMem j,norm_zero]
    exact le_max_right ..
  refine Eq.trans ?_ (dipole L E (mw.measurable.indicator measurableSet_closedBall) e u a)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet D from measurableSet_closedBall)] with p hp
  rw [indicator_of_mem hp]

end Dipole

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
