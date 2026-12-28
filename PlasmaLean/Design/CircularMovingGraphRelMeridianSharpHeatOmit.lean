/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatControl

/-! # Small omission of grazing momenta -/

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

theorem momentum_ne : ∀ᵐ p : Space, p 0 ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  let F : Space →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine Measure.addHaar_submodule volume F.ker ?_
  intro h
  have m : (!₂[1,0,0] : Space) ∈ F.ker := by rw [h]; trivial
  exact one_ne_zero (show (1:ℝ) = 0 from m)

def loss (pa : 0 < a) (M D : ℝ) :=
  2 * (M * ∫ p, 1 - gate pa D p ∂PhaseMoment.cap D)

theorem diff_int (pa : 0 < a) (D : ℝ) :
    Integrable (fun p => 1 - gate pa D p) (PhaseMoment.cap D) := by
  refine Integrable.of_bound
    (continuous_const.sub (gate_smooth pa D).continuous).aestronglyMeasurable 1 ?_
  filter_upwards with p
  have q := gate_bounds pa D p
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr q.2)]
  exact sub_le_self _ q.1

theorem loss_nonneg (pa : 0 < a) (pM : 0 ≤ M) (D : ℝ) : 0 ≤ loss pa M D :=
  mul_nonneg (by norm_num) (mul_nonneg pM (integral_nonneg
    fun p => sub_nonneg.mpr (gate_bounds pa D p).2))

/-- The momentum aperture may depend on the run parameters. The unit
error after spatial integration is independent of those parameters. -/
theorem choose_gate (M D R : ℝ) :
    ∃ (a : ℝ) (pa : 0 < a), Flux.area R * loss pa M D ≤ 1 := by
  let ap := fun n : ℕ => (1:ℝ)/(n+1)
  have p (n : ℕ) : 0 < ap n := by unfold ap; positivity
  let F := fun n (x : Space) => 1 - gate (p n) D x
  have e : Tendsto (fun n => ∫ x, F n x ∂PhaseMoment.cap D) atTop (𝓝 0) := by
    have u : Tendsto (fun n => 4*ap n) atTop (𝓝 0) := by
      simpa only [mul_zero,ap] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (4:ℝ)
    have l : ∀ᵐ x ∂PhaseMoment.cap D, Tendsto (fun n => F n x) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_of_ae momentum_ne,ae_restrict_mem measurableSet_ball] with x hx v
      apply tendsto_const_nhds.congr'
      filter_upwards [u.eventually_lt_const (abs_pos.mpr hx)] with n hn
      unfold F
      rw [gate_full (p n) (mem_closedBall_zero_iff.mp
        (ball_subset_closedBall v)) hn.le,sub_self]
    have j (n : ℕ) : ∀ᵐ x ∂PhaseMoment.cap D, ‖F n x‖ ≤ 1 := by
      filter_upwards with x
      have k := gate_bounds (p n) D x
      unfold F
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr k.2)]
      exact sub_le_self _ k.1
    simpa using tendsto_integral_of_dominated_convergence (μ:=PhaseMoment.cap D)
      (F:=F) (f:=fun _ => (0:ℝ)) (fun _ => 1)
      (fun n => (diff_int (p n) D).aestronglyMeasurable) (integrable_const 1) j l
  have c : Tendsto (fun n => Flux.area R * loss (p n) M D) atTop (𝓝 0) := by
    simpa only [mul_zero,F,loss] using (((e.const_mul M).const_mul 2).const_mul (Flux.area R))
  obtain ⟨n,hn⟩ := (c.eventually_lt_const zero_lt_one).exists
  exact ⟨_,p n,hn.le⟩


end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
