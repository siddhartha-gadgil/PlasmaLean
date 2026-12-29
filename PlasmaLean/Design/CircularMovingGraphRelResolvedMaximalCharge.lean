/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMaximalDense

/-! # A maximal inequality for a continuous adapted process with a martingale and integrable path cost -/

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

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace Maximal
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Gross.Tree Gross.Transition
variable {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {r c : ℝ}

section Finite
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ι : Type*} [LinearOrder ι] {ℱ : Filtration ι m} {G : Ω → ℝ}
    {X M : ι → Ω → ℝ}

variable [TopologicalSpace ι] [TopologicalSpace.SeparableSpace ι] [Nonempty ι]

/-- No adaptedness of the common path cost G is required. Each event
in the allocation is observable at the grid time at which it is charged.
Only the martingale is moved from that time to the final time. -/
theorem charge (m : Martingale M ℱ μ) (k : Integrable G μ)
    (a : ∀ t, Measurable[ℱ t] (X t))
    (v : ∀ᵐ z ∂μ, Continuous (fun t => X t z))
    (h : ∀ t, X t ≤ᵐ[μ] M t + G) (T : ι) (t : ∀ s, s ≤ T) (n : 0 ≤ᵐ[μ] X T)
    (p : 0 < r) :
    μ.real {z | ∃ t, r ≤ X t z} * r ≤ (∫ x, M T x ∂μ) + ∫ x, G x ∂μ := by
  have f := (m.integrable T).add k
  rw [← integral_add (m.integrable T) k]
  have b : Tendsto (fun c : ℝ => μ.real {z | ∃ t, r ≤ X t z} * c) (𝓝[<] r)
      (𝓝 (μ.real {z | ∃ t, r ≤ X t z} * r)) :=
    tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
  apply le_of_tendsto b
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds p),self_mem_nhdsWithin]
    with c (pc : 0 < c) (cr : c < r)
  refine dense f (n.trans (h T)) v (fun i => measurableSet_lt measurable_const (a i))
    ?_ pc.le cr
  intro i S u l
  have g : MeasurableSet S := ℱ.le i S u
  have j : (fun _ => c) ≤ᵐ[μ.restrict S] M i + G := by
    filter_upwards [ae_restrict_mem g,ae_restrict_of_ae (h i)] with z y w
    exact (show c < X i z from l y).le.trans w
  have e := integral_mono_ae (integrable_const c) ((m.integrable i).add k).integrableOn j
  simp only [Pi.add_apply] at e
  rw [setIntegral_const,smul_eq_mul,
    integral_add (m.integrable i).integrableOn k.integrableOn,m.setIntegral_eq (t i) u] at e
  rw [integral_add (m.integrable T).integrableOn k.integrableOn]
  exact e

end Finite

end Maximal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
