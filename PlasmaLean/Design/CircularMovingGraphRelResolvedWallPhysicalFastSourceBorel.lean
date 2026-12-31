/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompositePrimitive

/-! # Strong measurability of Hilbert representatives of L¹ records -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Charged
open TopologicalSpace

theorem by_metric {A : Type} [MetricSpace A] [SecondCountableTopology A]
    (f : ℝ → A) (h : ∀ a, Measurable (fun t => dist (f t) a)) :
    StronglyMeasurable f := by
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  apply Measurable.stronglyMeasurable
  apply measurable_of_isOpen
  intro S v
  have a : ∀ x : A, ∃ r : ℝ, x ∈ S → 0 < r ∧ ball x r ⊆ S := by
    intro x
    by_cases p : x ∈ S
    · obtain ⟨r,q,b⟩ := Metric.isOpen_iff.mp v x p
      exact ⟨r,fun _ => ⟨q,b⟩⟩
    exact ⟨0,fun k => (p k).elim⟩
  choose r j using a
  obtain ⟨T,u,c,b⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s:=S) (f:=fun x => ball x (r x)) (fun x i => mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds x (j x i).1))
  rw [show S = ⋃ x ∈ T, ball x (r x) from subset_antisymm b
    (iUnion₂_subset fun x i => (j x (u i)).2),preimage_iUnion₂]
  exact MeasurableSet.biUnion c fun x _ => measurableSet_lt (h x) measurable_const

private theorem shifted_lsc (W : RelJump.Square) :
    LowerSemicontinuous (fun u : Total => eLpNorm (⇑u - ⇑W) 2 Species.ν) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  refine isSeqClosed_iff_isClosed.mp fun u v hu huv => ?_
  obtain ⟨s, -, hs⟩ := (tendstoInMeasure_of_tendsto_Lp huv).exists_seq_tendsto_ae
  have w := Lp.eLpNorm_lim_le_liminf_eLpNorm (p:=2)
    (fun n => (Lp.aestronglyMeasurable (u (s n))).sub (Lp.aestronglyMeasurable W))
    _ ((Lp.aestronglyMeasurable v).sub (Lp.aestronglyMeasurable W))
    (hs.mono (fun _ a => a.sub tendsto_const_nhds))
  exact w.trans (liminf_le_of_frequently_le (Frequently.of_forall fun n => hu (s n)))

theorem same_square {X : ℝ → Total} {Y : ℝ → RelJump.Square} (m : StronglyMeasurable X)
    (e : ∀ t, ⇑(X t) =ᵐ[Species.ν] ⇑(Y t)) : StronglyMeasurable Y := by
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : MeasurableSpace Total := borel Total
  let : BorelSpace Total := ⟨rfl⟩
  let : MeasureTheory.IsSeparable Species.ν := instIsSeparableOfCountablyGeneratedOfSFinite Species.ν
  let : SecondCountableTopology RelJump.Square := Lp.SecondCountableTopology (μ:=Species.ν) (p:=2) (E:=ℝ)
  apply by_metric
  intro z
  have h : Measurable (fun t => (eLpNorm (⇑(X t)-⇑z) 2 Species.ν).toReal) :=
    ((shifted_lsc z).measurable.comp m.measurable).ennreal_toReal
  convert h using 1
  funext t
  rw [Lp.dist_def,eLpNorm_congr_ae ((e t).sub (EventuallyEq.rfl (f:=⇑z)))]

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
