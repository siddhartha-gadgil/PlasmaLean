/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSlices
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMeasured

/-! # All measured evolutions have the same finite-exposure approximation -/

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


variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {X : ℝ → Species.Phase → ℝ} {y T η γ : ℝ}

open Discrepancy.Comparison

def trialCost (q L T K : ℝ) := ((T+1) * charge K) * Real.sqrt (flowCost (charges q) L)

theorem trialCost_nonneg (q L : ℝ) (p : 0 ≤ K) (a : 0 ≤ T) : 0 ≤ trialCost q L T K := by
  unfold trialCost charge
  positivity

theorem current_gap {f g : Species.Phase → ℝ} (q L : ℝ) {A : ℝ}
    (v : MemLp g 2 Species.ν) (h : Angular.Bound (f-g) A) :
    ‖toCurrent q L f - current q L (pack g)‖ ≤ A * Real.sqrt (flowCost (charges q) L) := by
  have i := h.mem.add v
  rw [sub_add_cancel] at i
  rw [current_pack _ _ v,subtract q L i v,add_sub_cancel_left]
  exact current_cost _ _ h

theorem current_scaled (h : Trial X) (k : Budget b L hi K) (p : 0 ≤ K) (e : 0 < η)
    (m : Consistent d₀ X (T+1) η) (u : 0 < T) :
    ∀ᶠ y : ℝ in atTop, ∀ d : BalancedPulse b W S w Λ L F hi (clock y),
      Measurement d → ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (T/y)),
    ‖y • (d.evolution.J t - current₀ d) - current (chargeUnit ε) L (pack (X (y*t)))‖ ≤
      trialCost (chargeUnit ε) L T K * η := by
  have l : Tendsto (fun y : ℝ => T/y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    tendsto_id
  filter_upwards [phase_scaled d₀ h k p e m u,eventually_gt_atTop 0,
    l.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 10))] with y a q b
  intro d r
  have j : Ioc (0:ℝ) (T/y) ⊆ Ioc 0 10 := Ioc_subset_Ioc_right b.le
  filter_upwards [a d r,ae_restrict_of_ae_restrict_of_subset j (measured d₀ q.le r)]
    with t w v
  have f := current_gap (chargeUnit ε) L (h.test _).mem w
  rw [v] at f
  exact f.trans_eq (by unfold trialCost;ring)


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
