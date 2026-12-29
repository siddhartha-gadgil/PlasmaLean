/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyAverage

/-! # A centered quotient costs at most one spatial derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {f : Space → ℝ} {h : ℝ} (a : Fin 3)

theorem centered_mass (c : ContDiff ℝ ∞ f) (k : HasCompactSupport f) (p : 0 < h) :
    mass (centered h a f) ≤ mass (dx a f) := by
  let μ := (volume : Measure ℝ).restrict (Ioc (-h) h)
  let G := fun (t : ℝ) (x : Space) => dx a f (x + t • coordVec a)^2
  have d := (smooth_dx a c).continuous
  have l : HasCompactSupport (dx a f) := D_compact [a] k
  have cg : Continuous (Function.uncurry G) :=
    (d.comp (continuous_snd.add (continuous_fst.smul continuous_const))).pow 2
  have r (t) : ∫ x, G t x = mass (dx a f) := mass_shift (dx a f) (t • coordVec a)
  have sm : Integrable (Function.uncurry G) (μ.prod volume) := by
    refine (integrable_prod_iff cg.aestronglyMeasurable).mpr ⟨Eventually.of_forall ?_,?_⟩
    · intro t
      exact mass_int (f := fun x => dx a f (x + t • coordVec a))
        (d.comp (continuous_id.add continuous_const)) (compact_shift l (t • coordVec a))
    have e (t) : (∫ x, ‖Function.uncurry G (t,x)‖) = mass (dx a f) := by
      refine Eq.trans ?_ (r t)
      apply integral_congr_ae
      exact Eventually.of_forall fun x => Real.norm_of_nonneg (sq_nonneg _)
    simp_rw [e]
    exact integrableOn_const measure_Ioc_lt_top.ne
  apply le_of_mul_le_mul_left _ (show 0 < 2*h by positivity)
  have i := mass_int (smooth_centered c h a).continuous (compact_center k h a)
  have total : (∫ x, ∫ t, G t x ∂μ) = 2*h * mass (dx a f) := by
    rw [← integral_integral_swap (f:=G) sm]
    simp_rw [r]
    change (∫ _ in Ioc (-h) h, mass (dx a f)) = _
    rw [setIntegral_const,smul_eq_mul]
    congr 1
    rw [Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith)]
    ring
  refine le_trans ?_ total.le
  unfold mass
  rw [←integral_const_mul]
  exact integral_mono (i.const_mul _) sm.integral_prod_right (fun x => centered_sq a x c p)


end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
