/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatMask

/-! # Terminal Gaussian readings dominate thin stocks -/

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

def sample (F : Space → ℝ) (b z : ℝ) :=
  ∫ x, F x * bell (b^2) (x 1 - z)

variable {F : Space → ℝ}

theorem sample_int (j : Integrable F) (pb : 0 < b) (z : ℝ) :
    Integrable (fun x => F x * bell (b^2) (x 1 - z)) := by
  have m : Continuous (fun x : Space => bell (b^2) (x 1 - z)) := by
    unfold bell
    fun_prop
  refine j.mul_bdd (c:=(√(b^2))⁻¹) m.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (bell_pos (by positivity) _)]
  exact bell_le (by positivity) _

theorem sample_floor (j : Integrable F) (q : ∀ x, 0 ≤ F x) (pb : 0 < b) (R z : ℝ) :
    (∫ x in patch R z b, F x) ≤ b * exp (1/4) * sample F b z := by
  have l := sample_int j pb z
  have d : (exp (-1/4)/b) * (∫ x in patch R z b, F x) ≤ sample F b z := by
    rw [←integral_const_mul]
    apply le_trans _ (setIntegral_le_integral (s:=patch R z b) l (ae_of_all _
      fun x => mul_nonneg (q x) (bell_pos (by positivity) _).le))
    refine integral_mono_ae (j.restrict.const_mul _) l.restrict ?_
    filter_upwards [ae_restrict_mem (patch_compact ..).measurableSet] with x hx
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (bell_core pb hx.2) (q x)
  have e : b * exp (1/4) * (exp (-1/4)/b) = 1 := by
    rw [neg_div,exp_neg]
    field_simp
  apply le_trans _ (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ b * exp (1/4)))
  rw [←mul_assoc,e,one_mul]

variable (v : Spatial.Profiles d par f M N D)

theorem reading_eq (pa : 0 < a) (pr : 0 < R) (pb : 0 < b) (pα : 0 < α i)
    (ht : T ∈ Icc (0:ℝ) 10) (g : Space) :
    reading f pa pr D T b α g i = sample (mask v pa pr i T g) b := by
  funext z
  rw [reading,paired v pa pr pb pα,←integral_const_mul,sample]
  apply integral_congr_ae
  filter_upwards with x
  simp only [probe,(clock ht).self_of_nhds,one_mul,packet,profile,variance,shift,sub_self,
    cubic_eq le_rfl,zero_pow (by norm_num : 3 ≠ 0),zero_mul,add_zero,mask,portion]
  rw [← integral_const_mul,← integral_const_mul,←integral_const_mul,←integral_mul_const]
  apply integral_congr_ae
  filter_upwards with p
  ring

theorem stock_sample (pa : 0 < a) (pr : 0 < R) (pb : 0 < b)
    (pM : 0 ≤ M) (la : Flux.area R * loss pa M D ≤ 1)
    (i : Fin 6) (T z : ℝ) (g : Space) :
    (∫ x in patch R z b, stock (f T (x+g)) i) ≤
      b + b * exp (1/4) * sample (mask v pa pr i T g) b z := by
  have j := mask_int v pa pr i T g
  have k : IntegrableOn (fun _ => loss pa M D) (patch R z b) :=
    integrableOn_const (patch_compact ..).measure_ne_top
  apply le_trans (integral_mono_ae (stock_int v i T g R z b) (k.add j.restrict) ?_)
  · rw [integral_add' k j.restrict,setIntegral_const,smul_eq_mul]
    apply add_le_add _ (sample_floor j (fun x => (mask_bounds v pa pr i T g x).1) pb R z)
    apply le_trans (mul_le_mul_of_nonneg_right (Flux.width_bound R z pb.le) (loss_nonneg pa pM D))
    rw [mul_right_comm]
    exact mul_le_of_le_one_left pb.le la
  filter_upwards [ae_restrict_mem (patch_compact ..).measurableSet] with x hx
  rw [Pi.add_apply,mask,(Flux.cap pr).one_of_mem_closedBall hx.1,one_mul,add_comm (loss pa M D)]
  exact portion_error v pa pM i T (x+g)


end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
