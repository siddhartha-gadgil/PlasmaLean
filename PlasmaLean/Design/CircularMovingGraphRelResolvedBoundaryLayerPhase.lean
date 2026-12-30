/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerApprox

/-! # Strong uniform angular control for the limiting kinetic solution -/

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


/-- The angular orbit captures the whole initial layer up to an O(t) error in
the six-species phase norm. The representative at exceptional times is chosen
as the comparison orbit, without changing the spacetime equations. -/
theorem phase_uniform (d₀ : BalancedPulse b W S w Λ L F hi rate) :
    ∃ σ ∈ Ioc (0:ℝ) 1, ∃ K > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), ∀ r : Measurement d,
    ∀ t ∈ Ioc (0:ℝ) σ,
      Angular.Bound (defect x (chargeUnit ε) (J.state w Λ (S (w/Λ))) α t
        (realized r 0 t)) K := by
  obtain ⟨σ,j,K,p,a⟩ := phase_uniform_approx d₀
  refine ⟨σ,j,K,p,?_⟩
  intro α h d r t ht
  have s : t ∈ Ioc (0:ℝ) 10 := ⟨ht.1,ht.2.trans (j.2.trans (by norm_num))⟩
  unfold defect realized
  split
  next i =>
    have w := lower_quotient (t:=t⁻¹) i.choose_spec.1
      (angular_memLp d.profile.data (cubic_measurable α) (cubic_nonneg h) 2 s.1.le)
      (show MemLp (0 : Species.Phase → ℝ) 2 Species.ν from MemLp.zero) (Eventually.of_forall fun n =>
        (all_runs d s (d.evolution.z n)).1) i.choose_spec.2.2 p.le
    simp only [sub_zero] at w
    exact w (d.evolution.sample.mono.tendsto_atTop.eventually (a α h d t ht))
  rw [smul_zero,add_zero,sub_self,smul_zero]
  exact zero_bound p.le

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
