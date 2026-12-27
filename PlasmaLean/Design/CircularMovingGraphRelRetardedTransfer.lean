/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedPacket
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffScalar

/-! # Transferring the regularizer to the final test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff



def tester (a : Space → ℝ) (r : ℝ) (x : Space) : Pair →L[ℝ] ℝ :=
  a x • ContinuousLinearMap.fst ℝ ℝ Space +
    r • (fderiv ℝ a x).comp (ContinuousLinearMap.snd ℝ ℝ Space)

theorem tester_eval (a : Space → ℝ) (r : ℝ) (x : Space) (w : Pair) :
    tester a r x w = a x * w.1 + r * fderiv ℝ a x w.2 := rfl

variable {a : Space → ℝ} (k : MaxwellGroup.Kernel)
theorem tester_int (c : ContDiff ℝ 1 a) (h : HasCompactSupport a) (r : ℝ) :
    Integrable (tester a r) := by
  have i : Continuous (tester a r) := by
    have cf := c.continuous
    have fd := c.continuous_fderiv (by simp)
    unfold tester
    fun_prop
  apply i.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro h.isCompact
  intro x hx
  apply ContinuousLinearMap.ext
  intro w
  rw [tester_eval,image_eq_zero_of_notMem_tsupport hx,
    (notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq]
  simp

theorem tester_mix (c : ContDiff ℝ 1 a) (h : HasCompactSupport a) (r : ℝ) (l y : Space)
    (w : Pair) :
    (∫ x, k.f (x-y) * tester a r (x-l) w) = tester (mix k a) r (y-l) w := by
  simp only [tester_eval,mix_apply,mix_deriv k c h,mul_add]
  have i : Integrable (fun x => k.f (x-y) * a (x-l)) := by
    have z : Continuous (fun x => k.f (x-y) * a (x-l)) :=
      (k.smooth.continuous.comp (continuous_id.sub continuous_const)).mul
        (c.continuous.comp (continuous_id.sub continuous_const))
    exact z.integrable_of_hasCompactSupport
      ((k.compact.comp_homeomorph (Homeomorph.subRight y)).mul_right)
  have j : Integrable (fun x => k.f (x-y) * fderiv ℝ a (x-l) w.2) := by
    have z : Continuous (fun x => k.f (x-y) * fderiv ℝ a (x-l) w.2) :=
      (k.smooth.continuous.comp (continuous_id.sub continuous_const)).mul
        (((c.continuous_fderiv (by simp)).comp
          (continuous_id.sub continuous_const)).clm_apply continuous_const)
    exact z.integrable_of_hasCompactSupport
      ((k.compact.comp_homeomorph (Homeomorph.subRight y)).mul_right)
  simp_rw [← mul_assoc _ _ w.1,mul_left_comm _ r]
  rw [integral_add (i.mul_const _) (j.const_mul r),integral_mul_const,integral_const_mul]

theorem transfer (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i)
    (c : ContDiff ℝ 1 a) (h : HasCompactSupport a) (r : ℝ) (l : Space) (f : Total)
    (P : Pair →L[ℝ] Pair) :
    (∫ x, tester a r (x-l) (P (localQ q k f x,localJ m q pm k f x))) =
    ∫ z : Phase, tester (mix k a) r (z.1-l) (P (packet m q f z)) ∂ν := by
  let H (x : Space) (z : Phase) := k.f (x-z.1) * tester a r (x-l) (P (packet m q f z))
  have eq (x : Space) : tester a r (x-l) (P (localQ q k f x,localJ m q pm k f x)) =
      ∫ z, H x z ∂ν := by
    rw [← packet_shift m q pm k f x,← P.integral_comp_comm (packet_shift_int m q pm k f x),
      ← (tester a r (x-l)).integral_comp_comm (P.integrable_comp (packet_shift_int m q pm k f x))]
    simp only [H,map_smul,smul_eq_mul]
  have hi : Integrable (Function.uncurry H) (volume.prod ν) := by
    obtain ⟨M,p,b⟩ := boundK k
    have i := (tester_int c h r).comp_sub_right l
    have j := P.integrable_comp (packet_int m q pm f)
    have s := (i.norm.const_mul M).mul_prod j.norm
    have u := i.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (ν := ν))
    have v := j.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := volume (α := Space)))
    have g : Continuous (fun a : Space × Phase => k.f (a.1-a.2.1)) :=
      k.smooth.continuous.comp (continuous_fst.sub (continuous_fst.comp continuous_snd))
    refine s.mono' (g.aestronglyMeasurable.mul ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (u.prodMk v))) ?_
    filter_upwards with x
    simp only [Function.uncurry_def,H,norm_mul,mul_assoc]
    exact mul_le_mul (b _) (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) p
  simp_rw [eq]
  rw [integral_integral_swap hi]
  exact integral_congr_ae (ae_of_all _ fun z => tester_mix k c h r l z.1 _)

end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
