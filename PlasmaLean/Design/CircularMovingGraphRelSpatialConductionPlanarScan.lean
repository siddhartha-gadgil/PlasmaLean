/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarBlur

/-! # A segment through a spatially averaged column -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}


def scan (R : ℝ) (n : Space) (G : Space → ℝ) :=
  ∫ r in Icc (-R) R, ∫ y : Space, weights y * G (y+r • n)

variable {F : Space → Space} {p u n : Space} {G K : Space → ℝ}

theorem scan_integrable (m : Measurable G) (h : ∀ x, ‖G x‖ ≤ C) (R : ℝ) (n : Space) :
    Integrable (Function.uncurry fun r y => weights y * G (y+r • n))
      ((volume.restrict (Icc (-R) R)).prod volume) := by
  have a : Measurable (fun z : ℝ × Space => G (z.2+z.1 • n)) :=
    m.comp (show Measurable (fun z : ℝ × Space => z.2+z.1 • n) by fun_prop)
  exact (weights_integrable.comp_snd _).mul_bdd a.aestronglyMeasurable (.of_forall fun _ => h _)

theorem columnTest_scan (m : Measurable F) (h : ∀ x, ‖F x‖ ≤ C) (R : ℝ) (p u n : Space) :
    columnTest R F p u n = scan R n (fun x => ⟪F (x+p),u⟫) := by
  refine integral_congr_ae (.of_forall fun r => ?_)
  dsimp only
  rw [blur_scalar m h]
  exact integral_congr_ae (.of_forall fun y => by dsimp only; rw [add_right_comm,add_assoc])

theorem scan_line {g : ℝ → ℝ} (m : Measurable g) (h : ∀ z, ‖g z‖ ≤ C)
    (unit : ‖n‖ = 1) (stable : ∀ y : ℝ, |y| ≤ 1 → (∫ r in Icc (-R) R, g (r+y)) = U) :
    scan R n (fun x => g ⟪x,n⟫) = U := by
  have c : Continuous (fun x => ⟪x,n⟫) := continuous_id.inner continuous_const
  refine Eq.trans (integral_integral_swap (scan_integrable (m.comp c.measurable) (fun _ => h _) R n)) ?_
  have a : (∫ y, weights y * U) = U := by rw [integral_mul_const,weights_mass,one_mul]
  refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_)) a
  dsimp only [Function.comp_apply]
  rw [integral_const_mul]
  by_cases p : weights y = 0
  · rw [p,zero_mul,zero_mul]
  have e : |⟪y,n⟫| ≤ 1 := by
    apply (abs_real_inner_le_norm _ _).trans
    rw [unit,mul_one]
    exact weights_inside p
  refine congrArg (weights y * ·) (Eq.trans (integral_congr_ae ?_) (stable _ e))
  filter_upwards with r
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,unit]
  ring_nf

theorem scan_piece (m : Measurable G) (h : ∀ x, ‖G x‖ ≤ C)
    (unit : ‖n‖ = 1) {A : ℝ} (cap : ∀ x, weights x ≤ A)
    {r : ℝ} (hr : r ∈ Icc (-R) R) :
    ‖∫ y, weights y * G (y+r • n)‖ ≤
      A * ∫ x in closedBall (0:Space) (1+R), |G x| := by
  let s x := weights (x-r • n) * G x
  have trans : (∫ y, weights y * G (y+r • n)) = ∫ x, s x := by
    rw [← integral_add_right_eq_self s (r • n)]
    simp [s]
  have off (x : Space) (hx : x ∉ closedBall (0:Space) (1+R)) : s x = 0 := by
    refine mul_eq_zero_of_left (by_contra fun q => hx ?_) _
    rw [mem_closedBall_zero_iff,← sub_add_cancel x (r • n)]
    apply (norm_add_le _ _).trans
    rw [norm_smul,unit,mul_one,Real.norm_eq_abs]
    exact add_le_add (weights_inside q) (abs_le.mpr hr)
  have i : IntegrableOn G (closedBall 0 (1+R)) :=
    (integrableOn_const (C := C) (isCompact_closedBall (0:Space) (1+R)).measure_ne_top).mono'
      m.aestronglyMeasurable (.of_forall h)
  rw [trans,← setIntegral_eq_integral_of_forall_compl_eq_zero off,← integral_const_mul]
  refine norm_integral_le_of_norm_le (i.abs.const_mul A) (.of_forall fun x => ?_)
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (weights_nonneg _),Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (cap _) (abs_nonneg _)

/-- Local stability of the fixed-width segment under strong convergence
of the longitudinal component, without a trace on any line or surface. -/
theorem scan_cost (m : Measurable G) (h : ∀ x, ‖G x‖ ≤ C)
    (k : Measurable K) (l : ∀ x, ‖K x‖ ≤ U) (unit : ‖n‖ = 1)
    {A : ℝ} (cap : ∀ x, weights x ≤ A) :
    |scan R n G - scan R n K| ≤
      (A * volume.real (Icc (-R) R)) * ∫ x in closedBall (0:Space) (1+R), |G x - K x| := by
  have j := scan_integrable m h R n
  have b := scan_integrable k l R n
  have eq : scan R n G - scan R n K = scan R n (G-K) := by
    unfold scan
    refine Eq.trans (integral_sub j.integral_prod_left b.integral_prod_left).symm ?_
    refine integral_congr_ae ?_
    filter_upwards [j.prod_right_ae,b.prod_right_ae] with r a c
    rw [← integral_sub a c]
    simp only [Function.uncurry,Pi.sub_apply,mul_sub]
  rw [eq,← Real.norm_eq_abs,mul_right_comm]
  have bd (x) : ‖(G-K) x‖ ≤ C + U :=
    (norm_sub_le _ _).trans (add_le_add (h x) (l x))
  have fin := norm_integral_le_of_norm_le_const
    (μ := volume.restrict (Icc (-R) R))
    (f := fun r => ∫ y, weights y * (G-K) (y+r • n))
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hr =>
      scan_piece (m.sub k) bd unit cap hr)
  rwa [Measure.real,Measure.restrict_apply_univ] at fin

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
