/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesColdRest
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesRest

/-! # The thermal helium source vanishes at release -/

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

theorem law_ash (s : Sensors) (P : Parameters) (c : Calibrated)
    (x : Cell) (g : s.w.number 4 x = 0) (p : Space) :
    s.law c P x (3,p) = 0 := by
  simp [Sensors.law,Rel.Transfer.Window.source,Local.Reaction.physical,place,g]

theorem ash (d : BalancedPulse b W S w Λ L F hi rate) :
    ∀ᵐ z, ∀ᵐ p ∂Species.μ, p.1 = 3 → source d 0 (z,p) = 0 := by
  let a := Sensors.radial _ b.box F hi
  have i := orbit_seed d (le_refl 0)
  filter_upwards [collision_law (d.evolution.run 0).source i.sensors 0,
    i.sensors,i.locals,Measure.ae_ae_of_ae_prod (source_ae d le_rfl)] with z k h l e
  have g : a.w.number 4 (atPoint (data (orbit d 0)) z) = 0 := by
    rw [(a.counts h.1 4).2]
    apply integral_eq_zero_of_ae
    filter_upwards [species_ae l 4] with p q
    rw [q,orbit_zero,Pi.zero_apply,mul_eq_zero]
    exact Or.inr rfl
  filter_upwards [k,e] with p y t u
  rw [t,drive,Pi.sub_apply,y,Rates.product_drift i (z,p) (ge_of_eq u),sub_zero]
  rcases p with ⟨j,p⟩
  change j = 3 at u
  subst j
  exact law_ash a _ _ _ g p

theorem neutron (q L : ℝ) (p : Space) : cutoffWeight q L (5,p) = 0 := by
  unfold cutoffWeight
  by_cases h : (5,p) ∈ CapLocal.slab L
  · rw [indicator_of_mem h,Species.weight]
    exact zero_smul ℝ _
  rw [indicator_of_notMem h]

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
