/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeDuration

/-! # The marked target and its restriction to each velocity window -/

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
variable {F : Probe} {s r : ℝ}

theorem phase_ae {R : Event × Mark → Prop} (m : MeasurableSet {z | R z})
    (b : ContDiff ℝ ∞ h) (k : ∀ p, 0 ≤ h p)
    (w : ∀ z, ∀ᵐ p ∂cloud y i h z, R (z,p)) :
    ∀ᵐ z ∂phaseLaw D (cloud y i h), R z := by
  have q : Law ((y.u i).moment h) (Windows.flow y i h) (cloud y i h) :=
    weighted_law y i b k
  have n : MeasurableSet {z | ¬ R z} := m.compl
  rw [ae_iff,phaseLaw,Measure.bind_apply n (fibre_meas q).aemeasurable]
  refine Eq.trans ?_ (lintegral_zero (μ:=Clock.slab D 0 10))
  apply lintegral_congr
  intro z
  rw [fibre,Measure.map_apply measurable_prodMk_left n]
  exact ae_iff.mp (w z)

theorem phase_supported (b : ContDiff ℝ ∞ h) (k : ∀ p, 0 ≤ h p) :
    ∀ᵐ z ∂phaseLaw D (cloud y i h), z.2.1 = i ∧ h z.2.2 ≠ 0 := by
  apply phase_ae _ b k
  · intro z
    have e : MeasurableSet {m : Mark | m.1 = i ∧ h m.2 ≠ 0} :=
      (measurableSet_eq_fun measurable_fst measurable_const).inter
        (measurableSet_eq_fun (b.continuous.measurable.comp measurable_snd)
          measurable_const).compl
    apply (ae_map_iff measurable_prodMk_left.aemeasurable e).mpr
    have m : Measurable (part (y.u i).f h z.1 z.2) :=
      ((y.u i).parts b).meas.comp (measurable_const.prodMk measurable_id)
    apply (ae_withDensity_iff m.ennreal_ofReal).mpr
    filter_upwards with p j
    exact ⟨rfl,fun e => j (by simp [part,e])⟩
  exact (measurableSet_eq_fun measurable_snd.fst measurable_const).inter
    (measurableSet_eq_fun (b.continuous.measurable.comp measurable_snd.snd) measurable_const).compl

def target (F : Probe) (D : Set Space) (y : SI.System W) (i : Fin 4) (h : Space → ℝ) :=
  ∫ z, F.test (actual z) ∂phaseLaw D (cloud y i h)

theorem Basic.target_int (q : Basic D y i h μ) (F : Probe) :
    Integrable (fun z => F.test (actual z)) (phaseLaw D (cloud y i h)) := by
  let := q.finite_phase
  exact Integrable.of_bound (F.continuous.measurable.comp actual_meas).aestronglyMeasurable
    F.bound (ae_of_all _ fun _ => F.bounded _)

theorem Basic.frozen_error (q : Basic D y i h μ) (z : Around i h v δ) (F : Probe) :
    ‖(∫ u, Tree.frozen F v u ∂μ) - target F D y i h‖ ≤ F.scale * δ * Windows.occupancy D y i h := by
  let := q.finite_phase
  have m : Measurable (fun p : Event × Mark => F.test (p.1,v)) :=
    F.continuous.measurable.comp (measurable_fst.prodMk measurable_const)
  have b := Integrable.of_bound (μ:=phaseLaw D (cloud y i h)) m.aestronglyMeasurable
    F.bound (ae_of_all _ fun _ => F.bounded _)
  rw [q.frozen,target,← integral_sub b (q.target_int F),← q.occupancy,mul_comm,
    ← smul_eq_mul,← integral_const]
  apply norm_integral_le_of_norm_le (integrable_const _)
  filter_upwards [phase_supported q.regular q.positive] with p k
  apply (F.speed _ _ _).trans
  rw [norm_sub_rev,transportVelocity,k.1]
  exact mul_le_mul_of_nonneg_left (z _ k.2) F.l0

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
