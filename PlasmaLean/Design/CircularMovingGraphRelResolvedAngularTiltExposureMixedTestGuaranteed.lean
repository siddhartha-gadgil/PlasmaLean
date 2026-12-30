/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedTestFive

/-! # A uniform lower accuracy guarantee measured against the tritium rate -/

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

namespace Mixed

open Sensor

theorem guaranteed {m : ℝ → ℝ} {C η : ℝ} (h : Polarized d m C)
    (q : 0 < δ) (a : η ∈ Ioo (0:ℝ) 1) (M₀ : ℝ) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → 1 ≤ α 1 →
    Angular.six α ≤ M₀ * α 1 →
    ∀ d' : BalancedPulse b W S w Λ L F hi (clock α), ∀ r : Measurement d',
      Tritium.CommonFit d r δ η (c / α 1) := by
  obtain ⟨R,_,c,p,B,_,k⟩ := h.all_timing q a
  have l : 1 ≤ max 1 M₀ := le_max_left ..
  have f := zero_lt_one.trans_le l
  refine ⟨c/max 1 M₀,⟨div_pos p.1 f,(div_le_one f).mpr (p.2.trans l)⟩,?_⟩
  intro α n y i d' r
  obtain ⟨b,z⟩ := k α n d' r
  have u := clock_bounds R α
  have j : 0 < earlyClock R α := lt_of_lt_of_le (by have := n 0; have := n 2; positivity) u.1
  have v : c/max 1 M₀/α 1 ≤ c * (1+α 0+α 2) / earlyClock R α / (1+α 0+α 2) := by
    rw [z,div_div]
    exact div_le_div_of_nonneg_left p.1.le j
      (u.2.trans (i.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans y))))
  exact ⟨fun _ e => b.total.early _ (Ioc_subset_Ioc_right v e),
    fun D l g t E n _ e => (b.windows D l g t E n).early _ (Ioc_subset_Ioc_right v e)⟩

end Mixed

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
