/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicScalar

/-! # Pairing continuous cell paths with compact momentum kernels -/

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


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Space × Space → E} {C : ℝ}

def moment (u : One) (K : Space × Space → E) (x : Space) :=
  ∫ y, u y • K (x,y)

theorem moment_int (u : One) (x : Space) (c : Continuous K) (b : ∀ z, ‖K z‖ ≤ C) :
    Integrable (fun y => u y • K (x,y)) := by
  refine ((L1.integrable_coeFn u).norm.mul_const C).mono'
    ((Lp.stronglyMeasurable u).aestronglyMeasurable.smul
      ((c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)) ?_
  exact ae_of_all _ fun y => (norm_smul_le _ _).trans
    (mul_le_mul_of_nonneg_left (b _) (norm_nonneg _))

theorem moment_lip (u v : One) (x : Space) (c : Continuous K) (b : ∀ z, ‖K z‖ ≤ C) :
    dist (moment u K x) (moment v K x) ≤ dist u v * C := by
  rw [dist_eq_norm,moment,moment,← integral_sub (moment_int u x c b) (moment_int v x c b),
    L1.dist_eq_integral_dist,← integral_mul_const]
  have i : Integrable (fun y => dist (u y) (v y)) := by
    simp only [dist_eq_norm]
    exact ((L1.integrable_coeFn u).sub (L1.integrable_coeFn v)).norm
  apply norm_integral_le_of_norm_le (i.mul_const C)
  refine ae_of_all _ fun y => ?_
  rw [← sub_smul,dist_eq_norm]
  exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (b _) (norm_nonneg _))

theorem moment_continuous (u : One) (c : Continuous K) (b : ∀ z, ‖K z‖ ≤ C) :
    Continuous (moment u K) := by
  apply continuous_of_dominated (bound := fun x => ‖u x‖ * C)
  · exact fun x => (moment_int u x c b).aestronglyMeasurable
  · exact fun x => ae_of_all _ fun y => (norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_left (b _) (norm_nonneg _))
  · exact (L1.integrable_coeFn u).norm.mul_const C
  · exact ae_of_all _ fun y => continuous_const.smul
      (c.comp (continuous_id.prodMk continuous_const))

theorem moment_joint {f : ℝ → One} (h : Continuous f) (c : Continuous K)
    (b : ∀ z, ‖K z‖ ≤ C) :
    Continuous (fun z : ℝ × Space => moment (f z.1) K z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (g := fun w =>
    dist (f w.1) (f z.1) * C + dist (moment (f z.1) K w.2) (moment (f z.1) K z.2))
  · exact fun w => (dist_triangle _ (moment (f z.1) K w.2) _).trans
      (add_le_add_left (moment_lip _ _ w.2 c b) _)
  · have a := (tendsto_iff_dist_tendsto_zero.mp
      ((h.comp continuous_fst).tendsto z)).mul_const C
    have d := tendsto_iff_dist_tendsto_zero.mp
      (((moment_continuous (f z.1) c b).comp continuous_snd).tendsto z)
    simpa only [zero_mul,add_zero,Function.comp_apply] using a.add d

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
