/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatOmit

/-! # Species stock and the observed fraction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup PhaseMoment
variable {M N D J T ε : ℝ} {d : Calibrated} {par : Parameters}
    {f : ℝ → Space → Cell} {α : Fin 6 → ℝ} {i : Fin 6} {p X g : Space}
    {φ : Weight}

def stock (u : Cell) (i : Fin 6) := carrierWeight i * rawCount u i

theorem stock_sum (u : Cell) : carriers u = ∑ i, stock u i := by
  rw [carriers,moment_eq]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def ceiling (M D : ℝ) := 2 * (M * (PhaseMoment.cap D).real univ)

theorem ceiling_nonneg (pM : 0 ≤ M) (D : ℝ) : 0 ≤ ceiling M D :=
  mul_nonneg (by norm_num) (mul_nonneg pM measureReal_nonneg)

variable (v : Spatial.Profiles d par f M N D)

def portion (pa : 0 < a) (i : Fin 6) (t : ℝ) (X : Space) :=
  carrierWeight i * ∫ p, v.f i t X p * gate pa D p ∂PhaseMoment.cap D

include v in
theorem stock_eq (i : Fin 6) (t : ℝ) (X : Space) :
    stock (f t X) i = carrierWeight i * ∫ p, v.f i t X p ∂PhaseMoment.cap D := by
  rw [stock,rawCount,show PhaseMoment.cap D = volume.restrict (ball (0:Space) D) from rfl,
    ←integral_indicator measurableSet_ball]
  exact congrArg (carrierWeight i * ·) (integral_congr_ae (v.phase i t X))

theorem distribution_int (i : Fin 6) (t : ℝ) (X : Space) :
    Integrable (v.f i t X) (PhaseMoment.cap D) :=
  Integrable.of_bound (f_meas v i t X).aestronglyMeasurable M (f_bound v i t X)

include v in
theorem stock_bounds (i : Fin 6) (t : ℝ) (X : Space) :
    0 ≤ stock (f t X) i ∧ stock (f t X) i ≤ ceiling M D := by
  rw [stock_eq v]
  have q : 0 ≤ ∫ p, v.f i t X p ∂PhaseMoment.cap D :=
    integral_nonneg_of_ae ((v.bounds i t X).mono fun _ h => h.1.1)
  refine ⟨mul_nonneg (weight_pos i) q,?_⟩
  exact (mul_le_mul_of_nonneg_right (weight_le i) q).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      ((Real.norm_eq_abs _).ge.trans (norm_integral_le_of_norm_le_const (f_bound v i t X))))
      (by norm_num : (0:ℝ) ≤ 2))

include v in
theorem stock_carriers (i : Fin 6) (t : ℝ) (X : Space) :
    stock (f t X) i ≤ carriers (f t X) := by
  rw [stock_sum]
  exact Finset.single_le_sum (fun j _ => (stock_bounds v j t X).1) (Finset.mem_univ i)

theorem portion_bounds (pa : 0 < a) (i : Fin 6) (t : ℝ) (X : Space) :
    0 ≤ portion v pa i t X ∧ portion v pa i t X ≤ stock (f t X) i := by
  rw [stock_eq v,portion]
  constructor
  · apply mul_nonneg (weight_pos i)
    apply integral_nonneg_of_ae
    filter_upwards [v.bounds i t X] with p h
    exact mul_nonneg h.1.1 (gate_bounds pa D p).1
  apply mul_le_mul_of_nonneg_left _ (weight_pos i)
  refine integral_mono_ae (f_int v i t X (gate_smooth pa D).continuous)
    (distribution_int v i t X) ?_
  filter_upwards [v.bounds i t X] with p h
  exact mul_le_of_le_one_right h.1.1 (gate_bounds pa D p).2

theorem portion_error (pa : 0 < a) (pM : 0 ≤ M) (i : Fin 6) (t : ℝ) (X : Space) :
    stock (f t X) i ≤ portion v pa i t X + loss pa M D := by
  rw [stock_eq v,portion,←sub_le_iff_le_add',←mul_sub,
    ←integral_sub (distribution_int v i t X) (f_int v i t X (gate_smooth pa D).continuous)]
  apply le_trans (b:=carrierWeight i * (M * ∫ p, 1-gate pa D p ∂PhaseMoment.cap D))
  · apply mul_le_mul_of_nonneg_left _ (weight_pos i)
    rw [←integral_const_mul]
    refine integral_mono_ae ((distribution_int v i t X).sub (f_int v i t X
      (gate_smooth pa D).continuous)) ((diff_int pa D).const_mul M) ?_
    filter_upwards [v.bounds i t X] with p h
    rw [←mul_one (v.f i t X p),mul_assoc,one_mul,←mul_sub]
    exact mul_le_mul_of_nonneg_right h.1.2 (sub_nonneg.mpr (gate_bounds pa D p).2)
  exact mul_le_mul_of_nonneg_right (weight_le i) (mul_nonneg pM
    (integral_nonneg fun p => sub_nonneg.mpr (gate_bounds pa D p).2))


end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
