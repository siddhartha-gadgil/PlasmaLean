/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltClockApprox
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerPhase

/-! # Convergence of the complete regular phase derivative, uniform in the launch rates -/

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


theorem phase_six (d₀ : BalancedPulse b W S w Λ L F hi rate) {η : ℝ} (p : 0 < η) :
    ∃ σ ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), ∀ r : Measurement d,
    ∀ t > (0:ℝ), Angular.six α * t ≤ σ →
      Angular.Bound (quotient x (chargeUnit ε) (J.state w Λ (S (w/Λ))) α
        (realized r (regularSlope d₀)) t - regularSlope d) η := by
  obtain ⟨σ,j,a⟩ := phase_six_approx d₀ p
  refine ⟨σ,j,?_⟩
  intro α h d r t pt ht
  have l := le_mul_of_one_le_left pt.le (six_one h)
  have s : t ∈ Ioc (0:ℝ) 10 := ⟨pt,l.trans (ht.trans (j.2.trans (by norm_num)))⟩
  refine Angular.Bound.congr ?_ (EventuallyEq.rfl.sub (regular_congr d₀ d))
  unfold quotient defect realized
  split
  next i =>
    have w := lower_quotient (t:=t⁻¹) i.choose_spec.1
      (angular_memLp d.profile.data (cubic_measurable α) (cubic_nonneg h) 2 s.1.le)
      (regularSlope_mem d₀) (Eventually.of_forall fun n =>
        (all_runs d s (d.evolution.z n)).1) i.choose_spec.2.2 p.le
    exact w (d.evolution.sample.mono.tendsto_atTop.eventually (a α h d t pt ht))
  rw [add_sub_cancel_left,inv_smul_smul₀ pt.ne',sub_self]
  exact zero_bound p.le

end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
