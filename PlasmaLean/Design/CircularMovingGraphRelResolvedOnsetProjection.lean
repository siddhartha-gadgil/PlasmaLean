/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetQuadratic

/-! # The electric projection of the actual six-species source -/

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

def select : Fiber →L[ℝ] Fiber := injection.comp readE
def project : MaxwellGroup.State →L[ℝ] MaxwellGroup.State :=
  select.compLpL 2 volume

theorem select_electric (z : Space) : select (Species.electric z) = Species.electric z := by
  have h : readE (Species.electric z) = z := by
    ext i
    fin_cases i <;> simp [readE,Species.electric]
  rw [select,ContinuousLinearMap.comp_apply,h]
  rfl

theorem select_norm (f : Fiber) : ‖select f‖ = ‖readE f‖ := Species.electric_norm _

theorem select_magnetic (z : Space) : select (MaxwellGroup.magnetic z) = 0 := by
  rw [select,ContinuousLinearMap.comp_apply,read_electric,map_zero]

variable (d : BalancedPulse b W S w Λ L F hi rate)

theorem launch_magnetic : project (field v d.width d.length) = 0 := by
  apply Lp.ext
  filter_upwards [select.coeFn_compLpL (field v d.width d.length),d.matching.2.1,
    Lp.coeFn_zero Fiber 2 (volume : Measure Space)] with a p q r
  exact p.trans ((congrArg select q).trans ((select_magnetic _).trans r.symm))

theorem launch_electric : project (current₀ d) = current₀ d := by
  apply Lp.ext
  filter_upwards [select.coeFn_compLpL (current₀ d),(carries d).curl] with a p q
  exact p.trans ((congrArg select q).trans ((select_electric _).trans q.symm))

theorem current_electric :
    ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 10), project (d.evolution.J s) = d.evolution.J s := by
  filter_upwards [d.evolution.whole.current] with t j
  apply Lp.ext
  filter_upwards [select.coeFn_compLpL (d.evolution.J t),j] with a p q
  rw [project,p,q,sourceMoment,← select.integral_comp_comm (flow_int masses_pos _ _)]
  apply integral_congr_ae
  filter_upwards with a
  rw [map_smul,Species.weight,map_smul,select_electric]

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
