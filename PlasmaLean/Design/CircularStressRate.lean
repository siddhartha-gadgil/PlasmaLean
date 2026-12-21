/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStressFactor

/-! # Differentiating volume on a bounded invariant set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Stress

open PhaseData

theorem rate_zero {a : ℝ → Space → ℝ} (ca : Continuous (Function.uncurry a))
    {U : Set Space} (ms : MeasurableSet U) (cp : IsCompact (closure U))
    (fixed : ∀ t : ℝ, 0 ≤ t → (∫ x in U, factor a t x) = ∫ _ in U, (1:ℝ)) :
    (∫ x in U, a 0 x) = 0 := by
  let b := fun t x => a t x * factor a t x
  have cb : Continuous (Function.uncurry b) := ca.mul (factor_continuous ca)
  have cont (t : ℝ) : Continuous (factor a t) :=
    (factor_continuous ca).comp (continuous_const.prodMk continuous_id)
  have dc : Continuous (b 0) := cb.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M,bound⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1) |>.prod cp).exists_bound_of_continuousOn
    cb.continuousOn
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono subset_closure) cp.measure_lt_top⟩
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict U)
    (F := factor a) (F' := b) (bound := fun _ => M)
    (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
    (Eventually.of_forall fun t => (cont t).aestronglyMeasurable)
    ((cont 0).continuousOn.integrableOn_compact cp |>.mono_set subset_closure)
    dc.aestronglyMeasurable
    ((ae_restrict_mem ms).mono fun x hx t ht => bound (t,x) ⟨ht,subset_closure hx⟩)
    (integrable_const M) (Eventually.of_forall fun x t _ => factor_deriv ca x t)).2
  have e : HasDerivWithinAt (fun t => ∫ x in U, factor a t x) 0 (Ici 0) 0 :=
    (hasDerivAt_const (0:ℝ) (∫ _ in U, (1:ℝ))).hasDerivWithinAt.congr
      (fun t ht => fixed t ht) (fixed 0 le_rfl)
  have eq := d.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
  rw [e.derivWithin (uniqueDiffWithinAt_Ici 0)] at eq
  simpa [b,factor] using eq.symm

end Stress

end PlasmaLean.Circular.Construction.Flow
