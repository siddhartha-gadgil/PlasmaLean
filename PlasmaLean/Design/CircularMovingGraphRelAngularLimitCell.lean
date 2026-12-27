/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelProductLimitWeak
public import PlasmaLean.Design.CircularMovingGraphAngleTest
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Singular angular generator on moving kinetic patches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Sample
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup RelJump
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open scoped NNReal ENNReal ContDiff

variable {L : ℝ} {P : Parameters} {s : Sensors} {v : ℕ → Cell} {u : Cell}

theorem slot_box (e : StoppedCell P s L u) (i : Fin 6) :
    ∀ᵐ x : Space, ‖u (i,x)‖ ≤ s.v.M := by
  filter_upwards [species_ae e.box i] with x hx
  rw [Real.norm_of_nonneg hx.1]
  exact hx.2

theorem slot_meas (u : Cell) (i : Fin 6) :
    AEStronglyMeasurable (fun x => u (i,x)) volume :=
  ((Lp.stronglyMeasurable u).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable

theorem slot_ball (e : StoppedCell P s L u) (i : Fin 6) (g : Space → ℝ) :
    (∫ x in ball (0:Space) (L+1), u (i,x)*g x) = ∫ x, u (i,x)*g x := by
  rw [← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [species_ae e.support i] with x hx
  by_cases b : x ∈ ball (0:Space) (L+1)
  · exact indicator_of_mem b _
  rw [indicator_of_notMem b,hx (fun d => b (closedBall_subset_ball (lt_add_one L) d)),zero_mul]

theorem slot_l1 (e : CellLimit P s L v u) (i : Fin 6)
    (g : Space → ℝ) (ig : IntegrableOn g (ball 0 (L+1))) :
    Tendsto (fun n => ∫ x in ball (0:Space) (L+1), v n (i,x)*g x) atTop
      (𝓝 (∫ x in ball (0:Space) (L+1), u (i,x)*g x)) := by
  let K := ball (0:Space) (L+1)
  have pm := s.v.mp
  apply Metric.tendsto_nhds.mpr
  intro ε pe
  obtain ⟨a,_,b,c,d⟩ := Integrable.exists_hasCompactSupport_integral_sub_le ig
    (show 0 < (ε/3)/(s.v.M+1) by positivity)
  have close (w : Cell) (hw : StoppedCell P s L w) :
      dist (∫ x in K, w (i,x)*g x) (∫ x, a x*w (i,x)) ≤ ε/3 := by
    simp_rw [mul_comm (a _)]
    rw [← slot_ball hw i,dist_eq_norm,← integral_sub
      (Integrable.bdd_mul ig (slot_meas w i).restrict (ae_restrict_of_ae (slot_box hw i)))
      (d.bdd_mul (slot_meas w i).restrict (ae_restrict_of_ae (slot_box hw i)))]
    have l := (Integrable.sub ig d).norm.const_mul (s.v.M+1)
    refine (norm_integral_le_of_norm_le l ?_).trans ?_
    · filter_upwards [ae_restrict_of_ae (slot_box hw i)] with x hx
      simp only [Pi.sub_apply,← mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_right (hx.trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)
    rw [integral_const_mul,mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < s.v.M+1)).mp b
  filter_upwards [Metric.tendsto_nhds.mp (e.slot i c) (ε/3) (by positivity)] with n hn
  exact (dist_triangle4 _ (∫ x, a x*v n (i,x)) (∫ x, a x*u (i,x)) _).trans_lt (by
    have h := close u e.limit
    rw [dist_comm] at h
    linarith [close (v n) (e.seq n)])

theorem slot_angle (e : CellLimit P s L v u) (i : Fin 6)
    {f r : Space → ℝ} {M : ℝ} (c : ContDiff ℝ 2 f)
    (b : AngleTest.Rate (L+1) M r) {δ : ℕ → ℝ} (d : Tendsto δ atTop (𝓝[>] 0)) :
    Tendsto (fun n => ∫ x, v n (i,x)*AngleTest.operator f x (r x) (δ n)) atTop
      (𝓝 (∫ x, u (i,x)*(r x*AngleTest.lap f x))) := by
  have j := AngleTest.weak_star c b d (B:=s.v.M) (u:=fun n x => v n (i,x))
    (v:=fun x => u (i,x))
    (Eventually.of_forall fun n =>
      ⟨(slot_meas _ i).restrict,ae_restrict_of_ae (slot_box (e.seq n) i)⟩)
    (slot_l1 e i)
  simp_rw [fun n => slot_ball (e.seq n) i,slot_ball e.limit i] at j
  exact j

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Sample
