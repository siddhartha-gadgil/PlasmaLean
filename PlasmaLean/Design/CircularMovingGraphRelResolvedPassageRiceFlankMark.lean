/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlankDirected
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLongMark
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlipData

/-! # Lift a directional occupation estimate to the two marked regions -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}

variable {Q : Fin 4 → Measure Kinetic.Book} {r : Measurement d}
    {B C₀ H δ₀ δ K C : ℝ}

def DirSurvey {k : Preparation} (x : Zone k c 1) (Q : Fin 4 → Measure Kinetic.Book)
    (α : Fin 6 → ℝ) (R Z : ℝ → ℝ → ℝ) (ℓ B C δ : ℝ) : Prop :=
  ∀ i : Fin 4, Directed (Q i) (Gross.region (PhaseData.core R Z) ℓ)
    (Set.range (Forms.torusMap R Z)) i ℓ (α i.castSucc.castSucc) B C δ
    (unitFlux x (Forms.torusMap R Z) i)

theorem Law.dir_survey (e : EmbeddedTorus R Z)
    (cp : IsCompact (closure (PhaseData.core R Z))) (ne : (PhaseData.core R Z).Nonempty)
    (f : Set.range (Forms.torusMap (Λ • R) (Λ • Z)) ⊆ shieldInner v W w Λ)
    (h : Law r (Gross.region (PhaseData.core R Z) (SI.light*Λ))
      ((SI.light*Λ) • Forms.torusMap R Z) Q)
    (m : Measured r y K C) (obs : ObservationDomain v W w Λ A D)
    (laws : ∀ i, Kinetic.Dynamics D r.system i (Q i)) (rates : ∀ i, 0 ≤ α i)
    (roof : RoofAt b W R Z w Λ C₀) (k : SplitScale H C₀ δ₀ B δ)
    (j : 0 < C₀) (g : DirCostAt b W (PhaseData.core R Z) w Λ H δ₀) :
    DirSurvey x Q α R Z (SI.light*Λ) B C₀ δ := by

  intro i
  have z := mul_pos light_pos d.length
  have a : IsOpen (Gross.region (PhaseData.core R Z) (SI.light*Λ)) :=
    (Homeomorph.smulOfNeZero (SI.light*Λ) z.ne' : Space ≃ₜ Space).isOpenMap _
      (e.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _)
  exact (h.data i a.measurableSet).directed z j k (roof m obs laws h f i)
    (g m obs laws rates i) (mark_edge e cp ne z) (laws i).toProcess
    e.periodicTorus.isCompact_range_torusMap.isClosed
    (h.mark_traffic m.preserved e f i a.measurableSet)
    (fun _ s => by simpa only [dirTraffic,count,mul_comm] using
      (h.mark_count m.preserved e f i s).2)

structure BothDirected {k : Preparation} (x : Zone k c 1) (v : Device τ β)
    (Q : Fin 4 → Measure Kinetic.Book) (α : Fin 6 → ℝ) (ℓ B C δ : ℝ) : Prop where
  inner : DirSurvey x Q α v.pair.R v.pair.z ℓ B C δ
  outer : DirSurvey x Q α v.pair.S v.pair.w ℓ B C δ

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
