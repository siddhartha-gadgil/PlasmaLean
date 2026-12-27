/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import PlasmaLean.Design.CircularMovingGraphRelProductLimitLoss

/-! # Sharp phase ceilings from continuous momentum observations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species Rel.Transfer Mild
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped ENNReal

variable {η : Measure Space} [η.Regular] {d : ℕ → Space → ℝ} {f : Space → ℝ}
    {M C : ℝ}

/-- A uniform density ceiling upgrades continuous momentum convergence to
every L¹ test. This includes tests discontinuous on the edge of a stop. -/
theorem integrable_observation (i : ∀ n, Measurable (d n)) (j : Measurable f)
    (a : ∀ n, ∀ᵐ y ∂η, ‖d n y‖ ≤ C) (b : ∀ᵐ y ∂η, ‖f y‖ ≤ C)
    (m : ∀ g : Space → ℝ, Continuous g →
      Tendsto (fun n => ∫ y, g y * d n y ∂η) atTop (𝓝 (∫ y, g y * f y ∂η)))
    {φ : Space → ℝ} (v : Integrable φ η) :
    Tendsto (fun n => ∫ y, φ y * d n y ∂η) atTop (𝓝 (∫ y, φ y * f y ∂η)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  let B := |C|+1
  have bp : 0 < B := by unfold B; positivity
  obtain ⟨g,_,t,c,k⟩ := v.exists_hasCompactSupport_integral_sub_le
    (div_pos (show 0 < ε/4 by positivity) bp)
  have l {z : Space → ℝ} (q : Measurable z) (r : ∀ᵐ y ∂η, ‖z y‖ ≤ C) :
      dist (∫ y, φ y * z y ∂η) (∫ y, g y * z y ∂η) ≤ ε/4 := by
    rw [dist_eq_norm,← integral_sub (v.mul_bdd q.aestronglyMeasurable r)
      (k.mul_bdd q.aestronglyMeasurable r)]
    refine le_trans ?_ ((le_div_iff₀ bp).mp t)
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le ((v.sub k).norm.mul_const B) ?_
    filter_upwards [r] with y u
    rw [← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (u.trans ((le_abs_self _).trans
      (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _)
  filter_upwards [Metric.tendsto_nhds.mp (m g c) (ε/2) (by positivity)] with n h
  refine (dist_triangle4 _ (∫ y, g y * d n y ∂η) (∫ y, g y * f y ∂η) _).trans_lt ?_
  have y := l (i n) (a n)
  have z := l j b
  rw [dist_comm] at z
  linarith only [h,y,z]

/-- The a.e. phase ceilings survive on the same subsequence. Only a coarse
bound for the limit is needed to recover the sharper fuel cap. -/
theorem retain_ceiling [IsFiniteMeasure η] (i : ∀ n, Measurable (d n)) (j : Measurable f)
    (a : ∀ n, ∀ᵐ y ∂η, d n y ∈ Icc 0 M) (b : ∀ᵐ y ∂η, ‖f y‖ ≤ C)
    (m : ∀ g : Space → ℝ, Continuous g →
      Tendsto (fun n => ∫ y, g y * d n y ∂η) atTop (𝓝 (∫ y, g y * f y ∂η))) :
    ∀ᵐ y ∂η, f y ∈ Icc 0 M := by
  have p (n : ℕ) : ∀ᵐ y ∂η, ‖d n y‖ ≤ M :=
    (a n).mono fun _ e => (Real.norm_of_nonneg e.1).le.trans e.2
  have g (n : ℕ) := Integrable.of_bound (i n).aestronglyMeasurable _ (p n)
  have l := Integrable.of_bound j.aestronglyMeasurable _ b
  have r {S : Set Space} (e : MeasurableSet S) :
      Tendsto (fun n => ∫ y in S, d n y ∂η) atTop (𝓝 (∫ y in S, f y ∂η)) := by
    have w := integrable_observation i j
      (fun n => (p n).mono fun _ o => o.trans (le_max_left _ C))
      (b.mono fun _ o => o.trans (le_max_right M _)) m
      ((integrable_const (1:ℝ)).indicator e)
    simpa only [← Set.indicator_mul_left,one_mul,integral_indicator e] using w
  have lo := ae_nonneg_of_forall_setIntegral_nonneg l (fun _ e _ =>
    ge_of_tendsto' (r e) fun n => integral_nonneg_of_ae
      (ae_restrict_of_ae ((a n).mono fun _ h => h.1)))
  have hi := ae_le_of_forall_setIntegral_le l (integrable_const M)
    (fun _ e _ => le_of_tendsto' (r e) fun n =>
      setIntegral_mono_ae (g n).integrableOn (integrable_const M).integrableOn
        ((a n).mono fun _ h => h.2))
  exact lo.and hi

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
