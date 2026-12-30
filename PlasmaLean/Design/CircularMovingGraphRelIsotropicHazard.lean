/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicMoment

/-! # Regularity of the fuel attenuation coefficient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


open scoped ENNReal
namespace Isotropic
open Pulse.Exterior RelBackground Column Pulse.Discrepancy.Exterior


open Rel.Kernel.Local (hazard scaledRate accepted_smooth accepted_compact)

variable {k : Space × Space → ℝ} {V : ℝ → Cell}

theorem moment_regular (sk : ContDiff ℝ 1 k) (pk : HasCompactSupport k)
    {f : ℝ → One} (cf : Continuous f) :
    Regular (fun t => moment (f t) k) := by
  let A := ContinuousLinearMap.inl ℝ Space Space
  let K (p : Space × Space) := (fderiv ℝ k p).comp A
  have ck := sk.continuous_fderiv one_ne_zero
  have cK : Continuous K := ck.clm_comp continuous_const
  obtain ⟨C,bc⟩ := pk.exists_bound_of_continuous sk.continuous
  obtain ⟨D,bd⟩ := (pk.fderiv ℝ).exists_bound_of_continuous ck
  have bK (p : Space × Space) : ‖K p‖ ≤ D * ‖A‖ :=
    ((fderiv ℝ k p).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_right (bd p) (norm_nonneg _))
  have d (t : ℝ) (x : Space) : HasFDerivAt (moment (f t) k) (moment (f t) K x) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun z y => f t y • k (z,y)) (F' := fun z y => f t y • K (z,y))
      (bound := fun y => ‖f t y‖ * (D * ‖A‖)) univ_mem
    · exact Eventually.of_forall fun z => (moment_int (f t) z sk.continuous bc).aestronglyMeasurable
    · exact moment_int (f t) x sk.continuous bc
    · exact (moment_int (f t) x cK bK).aestronglyMeasurable
    · exact ae_of_all _ fun y z _ => (norm_smul_le _ _).trans
        (mul_le_mul_of_nonneg_left (bK _) (norm_nonneg _))
    · exact (L1.integrable_coeFn (f t)).norm.mul_const _
    · exact ae_of_all _ fun y z _ =>
        (((sk.differentiable one_ne_zero (z,y)).hasFDerivAt).comp z
          (hasFDerivAt_prodMk_left z y)).const_smul (f t y)
  refine ⟨moment_joint cf sk.continuous bc,fun t x => (d t x).differentiableAt,?_⟩
  simp only [(d _ _).fderiv]
  exact moment_joint cf cK bK

theorem hazard_regular (sk : ContDiff ℝ 1 k) (pk : HasCompactSupport k)
    (c : Continuous V) (i : Fin 6) :
    Regular (fun t => hazard volume k (fun y => V t (i,y))) := by
  have a (t : ℝ) : hazard volume k (fun y => V t (i,y)) = moment (slot i (V t)) k := by
    funext x
    apply integral_congr_ae
    filter_upwards [slot_ae i (V t)] with y h
    rw [h,smul_eq_mul,mul_comm]
  simp only [a]
  exact moment_regular sk pk ((slot i).continuous.comp c)

theorem scaled_smooth (P : Parameters) : ContDiff ℝ 1 (scaledRate P.c P.q) :=
  contDiff_const.mul ((accepted_smooth P.c).of_le (by simp))

theorem scaled_compact (P : Parameters) : HasCompactSupport (scaledRate P.c P.q) :=
  (accepted_compact P.c).mul_left

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
