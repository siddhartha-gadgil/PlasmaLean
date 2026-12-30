/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumWitness

/-! # Two transformations of incoming momentum pairs preserve their volume -/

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
open LaunchStress
open Bath (Direction)
open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open Rel.Collision (Incident)
variable {i : Incident} {p q j : Space} {o : Direction} {a : ℝ}
variable {f : ℝ → ℝ}

abbrev incidentVolume : Measure (Space × Space) := volume.prod volume

def invert (z : Space × Space) := (-z.1,-z.2)
def twist (z : Space × Space) := (turn z.2 z.1,z.2)

theorem invert_volume : MeasurePreserving invert incidentVolume incidentVolume :=
  (LinearIsometryEquiv.neg ℝ (E:=Space)).measurePreserving.prod
    (LinearIsometryEquiv.neg ℝ (E:=Space)).measurePreserving

theorem twist_volume : MeasurePreserving twist incidentVolume incidentVolume := by
  let g (q p : Space) := turn q p
  have m : Measurable (Function.uncurry g) := by
    unfold Function.uncurry g turn
    simp only [Submodule.reflection_singleton_apply,two_smul,RCLike.ofReal_real_eq_id,id_eq]
    fun_prop
  have u : MeasurePreserving (fun z : Space × Space => (id z.1,g z.1 z.2))
      incidentVolume incidentVolume :=
    (MeasurePreserving.id volume).skew_product (g:=g) m
      (ae_of_all _ fun q => (turn q).measurePreserving.map_eq)
  have s : MeasurePreserving Prod.swap incidentVolume incidentVolume :=
    Measure.measurePreserving_swap
  exact s.comp (u.comp s)

theorem average {U : Space × Space → Space × Space}
    (h : MeasurePreserving U incidentVolume incidentVolume)
    {F G : Space × Space → ℝ} (i : Integrable F incidentVolume)
    (g : ∀ z, G z = (F z + F (U z))/2) :
    Integrable G incidentVolume ∧
    (∫ z, F z ∂incidentVolume) = ∫ z, G z ∂incidentVolume := by
  have k : Integrable (fun z => F (U z)) incidentVolume := (h.integrable_comp i.aestronglyMeasurable).mpr i
  have j : (∫ z, F (U z) ∂incidentVolume) = ∫ z, F z ∂incidentVolume := by
    have a : AEStronglyMeasurable F (Measure.map U incidentVolume) := by
      rw [h.map_eq]
      exact i.aestronglyMeasurable
    rw [← integral_map h.measurable.aemeasurable a,h.map_eq]
  rw [funext g]
  exact ⟨(i.add k).div_const _, by
    rw [integral_div,integral_add i k]
    rw [j]
    ring⟩

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
