/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatKernel

/-! # Integrable bounds for the Gaussian derivatives -/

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

variable {t u v s h b R r z x y L a A K : ℝ}


/-- All spatial derivatives are renormalized to the same L¹ scale. -/
def envelope (u x : ℝ) :=
  |bell u x| + √u * |first u x| + √u^2 * |second u x| +
    √u^3 * |third u x| + √u^4 * |fourth u x|

theorem envelope_nonneg (u x : ℝ) : 0 ≤ envelope u x := by
  unfold envelope
  positivity

theorem envelope_scale (p : 0 < u) (x : ℝ) :
    envelope u x = (√u)⁻¹ * envelope 1 ((√u)⁻¹*x) := by
  have l := sqrt_pos_of_pos p
  have g := sq_sqrt p.le
  have e : bell 1 ((√u)⁻¹*x) = √u * bell u x := by
    rw [bell,bell,sqrt_one,div_one,mul_div_cancel₀ _ l.ne']
    congr 1
    field_simp
    rw [g]
    ring
  have f : first 1 ((√u)⁻¹*x) = √u ^ 2 * first u x := by
    rw [first,first,e]
    field_simp
    rw [g]
    ring
  have s : second 1 ((√u)⁻¹*x) = √u ^ 3 * second u x := by
    rw [second,second,e]
    field_simp
    generalize bell u x = c
    rw [← g,sqrt_sq l.le]
    ring
  have t : third 1 ((√u)⁻¹*x) = √u ^ 4 * third u x := by
    rw [third,third,e]
    field_simp
    generalize bell u x = c
    rw [← g,sqrt_sq l.le]
    ring
  have v : fourth 1 ((√u)⁻¹*x) = √u ^ 5 * fourth u x := by
    rw [fourth,fourth,e]
    field_simp
    generalize bell u x = c
    rw [← g,sqrt_sq l.le]
    ring
  simp only [envelope,e,f,s,t,v,sqrt_one,abs_mul,abs_pow,abs_of_pos l]
  field_simp

private theorem base_int (n : ℕ) :
    Integrable (fun x => x^n * bell 1 x) := by
  have i := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : 0 < (1:ℝ)/4)
    (show (-1:ℝ) < (n:ℝ) by linarith [(Nat.cast_nonneg (α:=ℝ) n)])
  simp only [rpow_natCast] at i
  apply i.congr
  filter_upwards with x
  rw [bell,sqrt_one,div_one]
  congr 2
  ring

theorem envelope_int_one : Integrable (envelope 1) := by
  have a : Integrable (fun x => bell 1 x) := by simpa using base_int 0
  have b : Integrable (fun x => first 1 x) := by
    apply ((base_int 1).const_mul (-1/2)).congr
    filter_upwards with x
    dsimp [first]
    ring
  have c : Integrable (fun x => second 1 x) := by
    apply (((base_int 2).sub (a.const_mul 2)).const_mul (1/4)).congr
    filter_upwards with x
    dsimp [second]
    ring
  have d : Integrable (fun x => third 1 x) := by
    apply (((base_int 3).neg.add ((base_int 1).const_mul 6)).const_mul (1/8)).congr
    filter_upwards with x
    dsimp [third]
    ring
  have e : Integrable (fun x => fourth 1 x) := by
    apply ((((base_int 4).sub ((base_int 2).const_mul 12)).add (a.const_mul 12)).const_mul (1/16)).congr
    filter_upwards with x
    dsimp [fourth]
    ring
  exact (((a.abs.add (b.abs.const_mul _)).add (c.abs.const_mul _)).add
    (d.abs.const_mul _)).add (e.abs.const_mul _)

def cost := ∫ x, envelope 1 x

theorem cost_nonneg : 0 ≤ cost := integral_nonneg (envelope_nonneg _)

theorem envelope_int (p : 0 < u) : Integrable (envelope u) := by
  rw [funext (envelope_scale p)]
  exact (((integrable_comp_mul_left_iff _ (by positivity : (√u)⁻¹ ≠ 0)).mpr
    envelope_int_one)).const_mul _

theorem envelope_mass (p : 0 < u) : (∫ x, envelope u x) = cost := by
  rw [funext (envelope_scale p),integral_const_mul]
  have a := Measure.integral_comp_smul_of_nonneg volume (envelope 1) (√u)⁻¹ (hR:=by positivity)
  simp only [Module.finrank_self,pow_one,smul_eq_mul] at a
  rw [a]
  unfold cost
  field_simp

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
