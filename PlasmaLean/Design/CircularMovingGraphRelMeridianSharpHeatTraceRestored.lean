/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceSharp

/-! # Conversion of kinetic moments to SI section current -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat.Signed

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup
variable {τ β c ε P₀ R₀ N Q D C Λ tol ρ γ η U M T J : ℝ}
    {w : Device τ β} {X : Zone w.a c 1} {Y : Zone w.a c 0.9}
    {par : Parameters} {sens : Sensors} {angle : Fin 6 → ℝ → ℝ}
    {W : Set Space}
    {run : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L sens angle W C Λ tol}
    {α : Fin 6 → ℝ} {i : Fin 6}
    {p g : Space}
open Spatial


theorem cell_moment (ε : ℝ) (u : Cell) :
    axisRead (Discrepancy.Exterior.cellFlow masses (charges (chargeUnit ε)) u) =
      ∑ i, charges (chargeUnit ε) i * moment i u := by
  have j := Discrepancy.Exterior.flow_int masses_pos (charges (chargeUnit ε)) u
  rw [Discrepancy.Exterior.cellFlow,←axisRead.integral_comp_comm j,
    integral_prod _ (axisRead.integrable_comp j),integral_count]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [moment,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [Species.weight,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  change u (i,p) * (charges (chargeUnit ε) i * normal (masses i) p) = _
  ring

theorem flow_scale (he : 0 < ε) (t : ℝ) (x : Space) :
    flow run t (SI.light • x) =
      ε * electricUnit ε * ∑ i, charges (chargeUnit ε) i * column run.cells i t x := by
  simp only [flow,density_restore run he,Spatial.back,inv_smul_smul₀ light_pos.ne',
    PiLp.smul_apply,smul_eq_mul,mul_pos_iff_of_pos_left light_pos]
  by_cases h : 0 < x 0
  · rw [ite_eq_left h]
    simp only [column,half,ite_eq_left h,one_mul]
    exact congrArg (ε * electricUnit ε * ·) (cell_moment ε (run.cells t x))
  simp [h,column,half]

def blur (F : ℝ → ℝ) (b z : ℝ) := ∫ y, bell (b^2) (y-z) * F y

theorem bell_scale (pr : 0 < r) (pb : 0 < b) (x z : ℝ) :
    bell ((r*b)^2) (r*x-r*z) = r⁻¹ * bell (b^2) (x-z) := by
  rw [bell,bell,←mul_sub,sqrt_sq (mul_pos pr pb).le,sqrt_sq pb.le,
    mul_pow,mul_pow]
  have e : -(r^2 * (x-z)^2)/(4*(r^2*b^2)) = -((x-z)^2)/(4*b^2) := by field_simp
  rw [e]
  field_simp

theorem bell_bound (pb : 0 < b) (z y : ℝ) : ‖bell (b^2) (y-z)‖ ≤ b⁻¹ := by
  have p : 0 < b^2 := by positivity
  rw [Real.norm_eq_abs,abs_of_pos (bell_pos p _)]
  exact (bell_le p _).trans_eq (by rw [sqrt_sq pb.le])

theorem bell_cont (b z : ℝ) : Continuous (fun y => bell (b^2) (y-z)) := by
  unfold bell
  fun_prop

theorem blur_si (he : 0 < ε) (pl : 0 < Λ) (pb : 0 < b)
    (ht : t ∈ Icc (0:ℝ) 10) (z : ℝ) :
    blur (amperes run t) (SI.light*b) (SI.light*z) =
      SI.light^3 * ∫ x, (SI.light⁻¹ * bell (b^2) (x 1-z)) * flow run t (SI.light • x) := by
  have p := light_pos
  rw [blur,amperes,← plane_weight (flow_slice run he pl ht).1
    (bell_cont (SI.light*b) (SI.light*z)).measurable
    (bell_bound (mul_pos p pb) (SI.light*z))]
  have k := Measure.integral_comp_smul_of_nonneg volume
    (fun x : Space => bell ((SI.light*b)^2) (x 1-SI.light*z) * flow run t x)
    SI.light (hR:=p.le)
  simp only [PiLp.smul_apply,smul_eq_mul,bell_scale p pb,Space,
    finrank_euclideanSpace,Fintype.card_fin] at k
  rw [k]
  field_simp


end Conduction.Transit.Heat.Signed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
