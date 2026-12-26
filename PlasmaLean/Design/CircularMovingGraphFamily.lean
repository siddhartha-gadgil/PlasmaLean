/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphEulerianWeak
public import PlasmaLean.Design.CircularMovingGraphRegularityWeak

/-! # Eulerian weak response from the actual graph metric -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

theorem weak_family (cp : IsCompact L) (sm : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2))
    (fix : ∀ t y, y ∉ L → D t y = 0) (mu : MeasurableSet U)
    (cb : ContDiff ℝ 2 B) (vac : ∀ x ∈ U ∩ L, fieldCurl B x = 0 ∧ fieldDiv B x = 0) :
    ∃ u : X → gradientSpace U, ContDiffAt ℝ 1 u 0 ∧ u 0 = 0 ∧
      (∀ᶠ t in 𝓝 0, (∀ w, WeakCorrection D U B t w ↔ w = u t) ∧
        ∀ P : AmbientShift, (∀ s, P.move s '' U = U) →
          ContDiff ℝ 1 (fun s => P.pullGradient U s (u t))) ∧
      ∀ t, ∃ z : gradientSpace U,
        (z.val =ᵐ[volume.restrict U] fun x =>
          (fderiv ℝ u 0 t).val x - gradient (fun y => ⟪B y,D t y⟫) x) ∧
        ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
          (∫ x in U, ⟪z.val x,gradient φ x⟫) =
          ∫ x in U, ⟪fieldCurl (fun y => cross (D t y) (B y)) x,gradient φ x⟫ := by
  have m : MemLp B 2 (volume.restrict (U ∩ L)) := by
    obtain ⟨M,hM⟩ := cp.exists_bound_of_continuousOn cb.continuous.continuousOn
    have : IsFiniteMeasure (volume.restrict (U ∩ L)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono inter_subset_right) cp.measure_lt_top⟩
    exact MemLp.of_bound cb.continuous.aestronglyMeasurable M
      ((ae_restrict_mem (mu.inter cp.measurableSet)).mono fun x hx => hM x hx.2)
  obtain ⟨u,c,z,eq,rate⟩ := graph_response D cp sm fix m
  refine ⟨u,c,z,?_,?_⟩
  · filter_upwards [eq,correction_one D cp sm fix mu isOpen_univ (subset_univ _)
      (cb.of_le (by norm_num)).contDiffOn] with t et ht
    exact ⟨et,ht _ ((et _).mpr rfl)⟩
  intro t
  have cv : ContDiff ℝ 2 (D t) := sm.comp (contDiff_const.prodMk contDiff_id)
  have kv : HasCompactSupport (D t) := HasCompactSupport.of_support_subset_isCompact cp
    (fun x hx => Classical.byContradiction fun n => hx (fix _ _ n))
  obtain ⟨w,h,pair⟩ := eulerian_weak mu cb cv kv cp (fix t) vac _ (rate t)
  refine ⟨w,h,?_⟩
  intro φ cφ kφ
  let p : potentials := ⟨φ,cφ,kφ⟩
  have e := pair (testVector U p)
  change ⟪w.val,(testVector U p).val⟫ = _ at e
  rw [L2.inner_def] at e
  exact (integral_congr_ae ((testVector_ae U p).mono fun x hx =>
    congrArg (fun v => ⟪w.val x,v⟫) hx.symm)).trans (e.trans
      (integral_congr_ae ((testVector_ae U p).mono fun x hx =>
        congrArg (fun v => ⟪fieldCurl (fun y => cross (D t y) (B y)) x,v⟫) hx)))

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
