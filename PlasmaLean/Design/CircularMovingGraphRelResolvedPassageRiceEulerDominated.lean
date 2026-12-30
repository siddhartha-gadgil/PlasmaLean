/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerParts

/-! # The spatial cutoff limit inside a compact product -/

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

variable {B : Set Space} {χ : ℕ → Space → ℝ} {K : Set (ℝ × Space)}

theorem slice_integral (k : IsCompact K) (b : IsCompact B) {f : Slice → ℝ}
    (c : Continuous f) :
    (∫ z in K ×ˢ B, f z) = ∫ t in K, ∫ x in B, f (t,x) := by
  rw [Measure.volume_eq_prod]
  exact setIntegral_prod f (c.continuousOn.integrableOn_compact (k.prod b))

theorem Window.integral_limit (l : Window A B χ) (a : Cuts.Regular A)
    (k : IsCompact K) {f : Slice → ℝ} (c : Continuous f) :
    Tendsto (fun n => ∫ z in K ×ˢ B, f z * χ n z.2) atTop
      (𝓝 (∫ t in K, ∫ x in A, f (t,x))) := by
  let P : Set Slice := Prod.snd ⁻¹' A
  have m : MeasurableSet P := a.op.measurableSet.preimage measurable_snd
  have pt : ∀ᵐ z : Slice ∂volume, z.2 ∉ frontier A := by
    rw [Measure.volume_eq_prod]
    have h : ∀ᵐ x : Space ∂volume, x ∉ frontier A := by
      rw [ae_iff]
      simpa using Grazing.frontier_null a
    exact Measure.quasiMeasurePreserving_snd.ae h
  have b : (∫ t in K, ∫ x in A, f (t,x)) = ∫ z in K ×ˢ B, P.indicator f z := by
    rw [setIntegral_indicator m,show K ×ˢ B ∩ P = K ×ˢ A by
      ext z; exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,l.core h.2⟩,h.2⟩⟩,
      Measure.volume_eq_prod]
    symm
    exact setIntegral_prod f ((c.continuousOn.integrableOn_compact (k.prod l.compact)).mono_set
      (Set.prod_mono_right l.core))
  rw [b]
  refine tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
    (fun n => (c.mul ((l.smooth n).continuous.comp continuous_snd)).aestronglyMeasurable)
    (c.norm.continuousOn.integrableOn_compact (k.prod l.compact)) ?_ ?_
  · intro n
    filter_upwards with z
    rw [norm_mul,Real.norm_eq_abs (χ n z.2),abs_of_nonneg (l.bounded n z.2).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (l.bounded n z.2).2
  filter_upwards [ae_restrict_of_ae pt] with z h
  have g := (l.tends z.2 h).const_mul (f z)
  by_cases q : z.2 ∈ A
  · rw [indicator_of_mem q,mul_one] at g
    rw [indicator_of_mem (show z ∈ P from q)]
    exact g
  rw [indicator_of_notMem q,mul_zero] at g
  rw [indicator_of_notMem (show z ∉ P from q)]
  exact g

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
