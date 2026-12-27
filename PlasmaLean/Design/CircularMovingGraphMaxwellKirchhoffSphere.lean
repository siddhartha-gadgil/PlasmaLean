/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupFree
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
public import Mathlib.Analysis.Fourier.LpSpace

/-! # The height law for the Euclidean sphere in three dimensions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

open Metric Real
open scoped RealInnerProductSpace
namespace Kirchhoff

local notation "Disk" => EuclideanSpace ℝ (Fin 2)

theorem slice {R : ℝ} (p : 0 < R) (f : ℝ → ℂ) (t : ℝ) :
    (∫ x : Disk, ({w : Disk × ℝ | ‖w.1‖^2 + w.2^2 < R^2}.indicator
      (fun w => f w.2)) (x,t)) =
      (Ioo (-R) R).indicator (fun t => ((π * (R^2 - t^2) : ℝ) : ℂ) * f t) t := by
  by_cases h : t ∈ Ioo (-R) R
  · have s : 0 < R^2 - t^2 := by nlinarith [h.1,h.2]
    have e (x : Disk) : (x,t) ∈ {w : Disk × ℝ | ‖w.1‖^2 + w.2^2 < R^2} ↔
        x ∈ ball (0 : Disk) (√(R^2-t^2)) := by
      rw [mem_ball_zero_iff,Real.lt_sqrt (norm_nonneg _)]
      exact lt_sub_iff_add_lt.symm
    have d : (fun x : Disk => ({w : Disk × ℝ | ‖w.1‖^2 + w.2^2 < R^2}.indicator
        (fun w => f w.2)) (x,t)) =
        (ball (0 : Disk) (√(R^2-t^2))).indicator (fun _ => f t) := by
      ext x
      by_cases q : x ∈ ball (0 : Disk) (√(R^2-t^2))
      · rw [indicator_of_mem q,indicator_of_mem ((e x).mpr q)]
      rw [indicator_of_notMem q,indicator_of_notMem (mt (e x).mp q)]
    rw [d,integral_indicator measurableSet_ball,setIntegral_const,indicator_of_mem h,
      measureReal_def,EuclideanSpace.volume_ball]
    norm_num [ENNReal.toReal_ofReal,s.le,Real.sq_sqrt,Real.pi_pos.le,Complex.real_smul]
    ring_nf
    simp
  rw [indicator_of_notMem h]
  have ht : R ≤ |t| := le_of_not_gt (mt abs_lt.mp h)
  have e (x : Disk) : (x,t) ∉ {w : Disk × ℝ | ‖w.1‖^2 + w.2^2 < R^2} := by
    change ¬ ‖x‖^2 + t^2 < R^2
    nlinarith [sq_abs t,sq_nonneg ‖x‖]
  simp [e]

theorem sliced_ball (e : Space) (he : ‖e‖ = 1) {f : ℝ → ℂ} (cf : Continuous f)
    {R : ℝ} (p : 0 < R) :
    (∫ x in ball (0 : Space) R, f ⟪e,x⟫) =
      ∫ t in (-R)..R, ((π * (R^2-t^2) : ℝ) : ℂ) * f t := by
  obtain ⟨u, hu⟩ := TauCeti.exists_orthogonalLineEuclideanIsometry (n := 2)
    (by simp [Space]) e he
  let g := (MeasurableEquiv.toLp 2 (Disk × ℝ)).trans u.toMeasurableEquiv
  have hg : MeasurePreserving g :=
    (WithLp.volume_preserving_toLp Disk ℝ).trans u.measurePreserving
  let D := {w : Disk × ℝ | ‖w.1‖^2 + w.2^2 < R^2}
  have eq (w : Disk × ℝ) : g w ∈ ball 0 R ↔ w ∈ D := by
    change u (WithLp.toLp 2 w) ∈ ball 0 R ↔ _
    rw [mem_ball_zero_iff,u.norm_map,← sq_lt_sq₀ (norm_nonneg _) p.le,
      WithLp.prod_norm_sq_eq_of_L2]
    simp [D]
  have eq' (w : Disk × ℝ) : (ball (0:Space) R).indicator
      (fun x => f ⟪e,x⟫) (g w) = D.indicator (fun w => f w.2) w := by
    by_cases h : w ∈ D
    · rw [indicator_of_mem h, indicator_of_mem ((eq w).mpr h),show ⟪e,g w⟫ = w.2 from hu w]
    rw [indicator_of_notMem h,indicator_of_notMem (mt (eq w).mp h)]
  have hi : IntegrableOn (fun x => f ⟪e,x⟫) (ball (0:Space) R) := by
    exact ((show Continuous (fun x => f ⟪e,x⟫) by fun_prop).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hg' := hg.integrable_comp_of_integrable (hi.integrable_indicator measurableSet_ball)
  simp only [Function.comp_def,eq'] at hg'
  rw [← integral_indicator measurableSet_ball,← hg.integral_comp']
  simp only [eq']
  change (∫ x, D.indicator (fun w => f w.2) x ∂volume.prod volume) = _
  rw [integral_prod_symm _ hg']
  unfold D
  simp_rw [slice p]
  rw [integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (by linarith)]

theorem both {f : ℝ → ℂ} (c : Continuous f) :
    HasDerivAt (fun s : ℝ => ∫ t in (-s)..s, f t) (f 1 + f (-1)) 1 := by
  have d (s : ℝ) : HasDerivAt (fun r => ∫ t in (0:ℝ)..r, f t) (f s) s :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  have h := (d 1).sub ((d (-1)).scomp 1 (hasDerivAt_id' (1:ℝ)).neg)
  simp only [Function.comp_def,neg_smul,one_smul,sub_neg_eq_add] at h
  apply h.congr_of_eventuallyEq
  filter_upwards with s
  rw [Pi.sub_apply,sub_eq_add_neg,← intervalIntegral.integral_symm,add_comm,
      intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable _ _)
      (c.intervalIntegrable _ _)]

abbrev sphereLaw := (volume : Measure Space).toSphere

theorem height (e : Space) (he : ‖e‖ = 1) {f : ℝ → ℂ} (c : Continuous f) :
    (∫ ω : sphere (0 : Space) 1, f ⟪e, (ω : Space)⟫ ∂sphereLaw) =
      2 * π * ∫ t in (-1:ℝ)..1, f t := by
  have d := (show Continuous (fun x => f ⟪e,x⟫) by fun_prop).continuousOn.hasDerivAt_setIntegral_ball
    (μ := volume) (c := (0:Space)) (show (1:ℝ) ∈ Ioo 0 2 by constructor <;> norm_num)
  simp only [one_pow,one_smul,zero_add] at d
  let g (t : ℝ) := (t:ℂ)^2 * f t
  have cg : Continuous g := by unfold g; fun_prop
  have a := ((((Complex.ofRealCLM.hasDerivAt (x := 1)).pow 2).mul (both c)).sub
    (both cg)).const_mul (π:ℂ)
  have h : (fun r : ℝ => ∫ x in ball (0:Space) r, f ⟪e,x⟫) =ᶠ[𝓝 1]
      (fun r : ℝ => (π:ℂ) * ((r:ℂ)^2 * (∫ t in (-r)..r, f t) - ∫ t in (-r)..r, g t)) := by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with r hr
    rw [sliced_ball e he c hr,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        ((show Continuous (fun x => (r:ℂ)^2 * f x) by fun_prop).intervalIntegrable _ _) (cg.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    unfold g
    push_cast
    ring
  have j := d.unique (a.congr_of_eventuallyEq h)
  rw [j]
  simp [g]
  ring

end Kirchhoff
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
