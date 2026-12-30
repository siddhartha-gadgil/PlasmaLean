/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumClock

/-! # A common lower interval independent of ash and neutron scattering -/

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

open Rel.Transfer Rel.Kernel.Local.Reaction

theorem lower {m : ℝ → ℝ} {C η : ℝ} (h : Sensor.Polarized d m C) (q : 0 < δ)
    (j : η ∈ Ioo (0:ℝ) 1) (R : ℝ) :
    ∃ a ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → α 0 ≤ R → α 2 ≤ R →
    ∀ d' : BalancedPulse b W S w Λ L F hi (Mixed.clock α), ∀ r : Measurement d',
      Tritium.CommonFit d r δ η (a / pairClock α) := by
  obtain ⟨Y,_,c,p,B,_,k⟩ := h.four_timing q j
  have i : 1 ≤ max 1 (1+R+R) := le_max_left ..
  have l := zero_lt_one.trans_le i
  refine ⟨c/max 1 (1+R+R),⟨div_pos p.1 l,(div_le_one l).mpr (p.2.trans i)⟩,?_⟩
  intro α n g b₀ d' r
  obtain ⟨b,y⟩ := k α n d' r
  have t : 0 < early Y α := lt_of_lt_of_le (by linarith [n 0,n 2]) (early_bounds Y α).1
  have v : c/max 1 (1+R+R)/pairClock α ≤
      c * (1+α 0+α 2) / early Y α / (1+α 0+α 2) := by
    rw [y,div_div]
    exact div_le_div_of_nonneg_left p.1.le t (early_le _ _ g b₀)
  exact ⟨fun _ e => b.total.early _ (Ioc_subset_Ioc_right v e),
    fun D l g t E n _ e => (b.windows D l g t E n).early _ (Ioc_subset_Ioc_right v e)⟩

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
