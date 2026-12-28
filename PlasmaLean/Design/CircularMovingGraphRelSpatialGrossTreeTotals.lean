/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeNarrow

/-! # The measured phase target and exposure sum exactly over all children -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {M : S → Measure Code}

theorem Family.regular (r : Family D y i δ h g M) : ContDiff ℝ ∞ h :=
  (funext r.resolution.sum) ▸ ContDiff.sum r.resolution.smooth

theorem Family.positive (r : Family D y i δ h g M) (p : Space) : 0 ≤ h p := by
  rw [← r.resolution.sum p]
  exact Finset.sum_nonneg fun v hv => r.resolution.nonneg v hv p

theorem phase_apply {A : Set (Event × Mark)} (m : MeasurableSet A)
    (b : ContDiff ℝ ∞ h) (n : ∀ p, 0 ≤ h p) :
    phaseLaw D (cloud y i h) A =
      ∫⁻ z, cloud y i h z (Prod.mk z ⁻¹' A) ∂Clock.slab D 0 10 := by
  have q : Law ((y.u i).moment h) (Windows.flow y i h) (cloud y i h) :=
    weighted_law y i b n
  rw [phaseLaw,Measure.bind_apply m (fibre_meas q).aemeasurable]
  simp only [fibre,Measure.map_apply measurable_prodMk_left m]

theorem Family.phase (r : Family D y i δ h g M) :
    (∑ v : S, phaseLaw D (cloud y i (g v))) = phaseLaw D (cloud y i h) := by
  ext A m
  rw [sum_apply,phase_apply m r.regular r.positive]
  have b (v : S) := phase_apply (D:=D) (y:=y) (i:=i) m
    (r.children v).regular (r.children v).positive
  have k (v : S) (_ : v ∈ Finset.univ) :
      Measurable (fun z => cloud y i (g v) z (Prod.mk z ⁻¹' A)) :=
    (weighted_law y i (r.children v).regular (r.children v).positive).joint _ m
  simp only [b]
  rw [← lintegral_finsetSum _ k]
  apply lintegral_congr
  intro z
  rw [Finset.sum_coe_sort S (fun v => cloud y i (g v) z (Prod.mk z ⁻¹' A)),
    ← sum_apply,r.resolution.measure]

theorem Family.target (r : Family D y i δ h g M) (F : Probe) :
    (∑ v : S, Tree.target F D y i (g v)) = Tree.target F D y i h := by
  unfold Tree.target
  rw [← r.phase]
  exact (integral_finsetSum_measure (fun v _ => (r.children v).target_int F)).symm

theorem Family.occupation (r : Family D y i δ h g M) (j : Assembly D y i h M P) :
    (∑ v : S, occupancy D y i (g v)) = occupancy D y i h := by
  rw [← (r.merge j).occupancy,measureReal_def,← r.phase,sum_apply]
  let (v : S) := (r.children v).finite_phase
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun v _ => (r.children v).occupancy.symm

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
