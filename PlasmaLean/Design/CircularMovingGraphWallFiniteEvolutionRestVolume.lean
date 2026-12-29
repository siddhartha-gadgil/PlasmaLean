/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionRestVacuum

/-! # First variation of volume for a bounded cell and a C¹ displacement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Rest

variable {D W : Set Space} {V B : Space → Space}

theorem div_int (cp : IsCompact (closure W)) (c : ContDiff ℝ 1 V) :
    IntegrableOn (fieldDiv V) W := by
  rw [trace_eq]
  exact ((divergenceCLM.continuous.comp (c.continuous_fderiv
    one_ne_zero)).continuousOn.integrableOn_compact cp).mono_set subset_closure

theorem jac_pos (cp : IsCompact (closure W)) (c : ContDiff ℝ 1 V) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ x ∈ W, 0 < pathJac V r x := by
  have d : Continuous (Function.uncurry (pathJac V)) :=
    material_det.continuous.comp (continuous_const.add
      (continuous_fst.smul ((c.continuous_fderiv one_ne_zero).comp continuous_snd)))
  have sub : ({0} : Set ℝ) ×ˢ closure W ⊆ {p | 0 < Function.uncurry (pathJac V) p} := by
    rintro ⟨r,x⟩ ⟨(rfl : r = 0),_⟩
    simp
  obtain ⟨U,T,o,_,u,t,h⟩ := generalized_tube_lemma isCompact_singleton cp
    (isOpen_lt continuous_const d) sub
  filter_upwards [o.mem_nhds (u (mem_singleton 0))] with r hr x hx
  exact h (show (r,x) ∈ U ×ˢ T from ⟨hr,t (subset_closure hx)⟩)

/-- The determinant is a cubic polynomial in the scalar parameter, so
integrating its linear coefficient needs just one spatial derivative. -/
theorem volume_rate (cp : IsCompact (closure W)) (c : ContDiff ℝ 1 V) :
    deriv (fun r => ∫ x in W, pathJac V r x) 0 = ∫ x in W, fieldDiv V x := by
  have d := c.continuous_fderiv one_ne_zero
  have k (f : Space → ℝ) (a : Continuous f) : IntegrableOn f W :=
    (a.continuousOn.integrableOn_compact cp).mono_set subset_closure
  have b : Continuous (fieldDiv V) := by rw [trace_eq]; exact divergenceCLM.continuous.comp d
  have e : jacSecond V = fun x => fieldDiv V x ^ 2 -
      divergenceCLM ((fderiv ℝ V x).comp (fderiv ℝ V x)) := by
    funext x
    rw [jacSecond,divOp_eq_divergence]
    rfl
  have j : IntegrableOn (jacSecond V) W := by
    rw [e]
    exact k _ ((b.pow 2).sub (divergenceCLM.continuous.comp (d.clm_comp d)))
  have a : IntegrableOn (fun x => (fderiv ℝ V x).det) W :=
    k _ (material_det.continuous.comp d)
  have q (r : ℝ) : (∫ x in W, pathJac V r x) =
      (∫ _ in W, (1:ℝ)) + r * (∫ x in W, fieldDiv V x) +
      r^2 * ((∫ x in W, jacSecond V x) / 2 + r * (∫ x in W, (fderiv ℝ V x).det)) := by
    have f := k (fun _ => 1) continuous_const
    have g := (div_int cp c).const_mul r
    have m := j.div_const 2
    have n := a.const_mul r
    simp_rw [pathJac_eq]
    have f1 : IntegrableOn (fun x => 1 + r * fieldDiv V x) W := f.add g
    have f2 : IntegrableOn (fun x => jacSecond V x / 2 + r * (fderiv ℝ V x).det) W := m.add n
    rw [integral_add f1 (f2.const_mul (r^2)),integral_add f g,
      integral_const_mul,integral_const_mul,integral_add m n,integral_div,integral_const_mul]
  simp_rw [q]
  have h := hasDerivAt_id' (0:ℝ)
  simpa [Pi.add_def,Pi.mul_def,Pi.pow_def] using
    (((h.mul_const (∫ x in W, fieldDiv V x)).const_add (∫ _ in W, (1:ℝ))).add
    ((h.pow 2).mul ((h.mul_const (∫ x in W, (fderiv ℝ V x).det)).const_add
      ((∫ x in W, jacSecond V x)/2)))).deriv

end Rest

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
