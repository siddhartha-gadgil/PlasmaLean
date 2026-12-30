/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureCylinder

/-! # Continuity of spatial and momentum derivatives in exposure -/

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


variable {X Y : ℝ → Species.Phase → ℝ} {y T η : ℝ}

theorem Profile.grad (h : Profile X) :
    Continuous (fun p : ℝ × Species.Phase => derivative (X p.1) p.2) := by
  have c : Continuous (fun p : Fin 6 × ℝ × Space × Space =>
      derivative (X p.2.1) (p.2.2.1,p.1,p.2.2.2)) := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    let f (p : ℝ × Space × Space) := X p.1 (p.2.1,i,p.2.2)
    have u : ContDiff ℝ ∞ f := h.smooth i
    have e (p : ℝ × Space × Space) :
        derivative (X p.1) (p.2.1,i,p.2.2) =
          (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ (Space × Space)) := by
      have j := ((u.differentiable (by simp)) p).hasFDerivAt
      exact (j.comp p.2 ((hasFDerivAt_const p.1 p.2 (𝕜:=ℝ)).prodMk
        (hasFDerivAt_id _))).fderiv
    simp_rw [e]
    exact (u.continuous_fderiv (by simp)).clm_comp continuous_const
  exact c.comp (show Continuous (fun p : ℝ × Species.Phase =>
    (p.2.2.1,p.1,p.2.1,p.2.2.2)) by fun_prop)


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
