/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerPhase
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerSplit

/-! # Uniform separation of the two relaxing currents from the regular remainder -/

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


theorem current_cost (q L : ℝ) {f : Species.Phase → ℝ}
    (h : Angular.Bound f K) :
    ‖toCurrent q L f‖ ≤ K * Real.sqrt (flowCost (charges q) L) := by
  have p : 0 ≤ flowCost (charges q) L := integral_nonneg fun _ => sq_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg h.nonneg (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt p]
  exact (toCurrent_bound q L f).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (size_nonneg _) h.le 2) p)

/-- The leading angular current depends only on the deuteron and electron
rates. The other four rates can be arbitrarily large on the same interval. -/
theorem current_uniform (d₀ : BalancedPulse b W S w Λ L F hi rate) :
    ∃ σ ∈ Ioc (0:ℝ) 1, ∃ K > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), Measurement d →
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) σ),
      ‖t⁻¹ • (d.evolution.J t - current₀ d) - pulseSlope d₀.profile.data α t‖ ≤ K := by
  obtain ⟨σ,j,K,p,a⟩ := phase_uniform d₀
  let C := K * Real.sqrt (flowCost (charges (chargeUnit ε)) L)
  have h : 0 ≤ C := mul_nonneg p.le (Real.sqrt_nonneg _)
  refine ⟨σ,j,C+1,by positivity,?_⟩
  intro α hp d r
  have k := measured_split hp (realized_rep r 0)
    (show MemLp (0 : Species.Phase → ℝ) 2 Species.ν from MemLp.zero)
    (U:=pulseSlope d₀.profile.data α) (fun _ z => pulseSlope_ae d₀.profile.data hp z)
  have sub : Ioc (0:ℝ) σ ⊆ Ioc 0 10 := Ioc_subset_Ioc_right (j.2.trans (by norm_num))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub k,
    ae_restrict_mem measurableSet_Ioc] with t u ht
  have n := a α hp d r t ht
  rw [u,add_sub_cancel_left,quotient,← subtract _ _ n.mem MemLp.zero]
  exact (current_cost _ _ n).trans (le_add_of_nonneg_right zero_le_one)

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
