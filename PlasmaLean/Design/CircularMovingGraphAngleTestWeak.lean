/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAngleTestMajorant

/-! # Angular test convergence -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.AngleTest
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ContDiff RealInnerProductSpace

variable {f : Space → ℝ} {ν : Space → ℝ} {P M : ℝ}

theorem off_zero (P : ℝ) : ∀ᵐ x ∂volume.restrict (ball (0 : Space) P),
    x ∈ ball (0:Space) P ∧ x ≠ 0 :=
  (ae_restrict_mem measurableSet_ball).and (ae_restrict_of_ae (by simp [ae_iff]))

theorem integrable (c : ContDiff ℝ 2 f) (q : Rate P M ν) :
    IntegrableOn (fun x => ν x * lap f x) (ball 0 P) ∧
    ∀ h : ℝ, 0 < h → IntegrableOn (fun x => operator f x (ν x) h) (ball 0 P) := by
  obtain ⟨A,b⟩ := domination c q
  constructor
  · refine (majorant P A).mono' (q.1.mul (lap_cont c).measurable).aestronglyMeasurable ?_
    filter_upwards [off_zero P] with x hx
    rw [Real.norm_eq_abs]
    exact (b x hx.1 hx.2).1
  intro h ph
  refine (majorant P A).mono' (op_meas c q.1 h).aestronglyMeasurable ?_
  filter_upwards [off_zero P] with x hx
  rw [Real.norm_eq_abs]
  exact (b x hx.1 hx.2).2 h ph

theorem strong (c : ContDiff ℝ 2 f) (q : Rate P M ν) :
    Tendsto (fun h => ∫ x in ball (0:Space) P,
      |operator f x (ν x) h - ν x * lap f x|) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A,b⟩ := domination c q
  suffices h : Tendsto (fun h => ∫ x in ball (0:Space) P,
      |operator f x (ν x) h - ν x * lap f x|) (𝓝[>] 0)
      (𝓝 (∫ _ in ball (0:Space) P, (0:ℝ))) by simpa using h
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    ((majorant P A).add (majorant P A)) ?_
  · filter_upwards with h
    exact ((op_meas c q.1 h).sub (q.1.mul (lap_cont c).measurable)).aestronglyMeasurable.norm.congr
      (ae_of_all _ fun _ => Real.norm_eq_abs _)
  · filter_upwards [self_mem_nhdsWithin] with h ph
    filter_upwards [off_zero P] with x hx
    rw [Real.norm_eq_abs,abs_abs]
    obtain ⟨l,r⟩ := b x hx.1 hx.2
    exact (abs_sub _ _).trans (add_le_add (r h ph) l)
  filter_upwards [off_zero P] with x hx
  simpa using ((pointwise c x (q.2 x hx.1 hx.2).1).sub_const (ν x*lap f x)).abs

/-- Varying bounded phase densities may be passed to the limit by
testing only against the fixed limiting function. -/
theorem weak_limit (c : ContDiff ℝ 2 f) (q : Rate P M ν)
    {ι : Type*} {l : Filter ι} {δ : ι → ℝ} (lim : Tendsto δ l (𝓝[>] 0))
    {u : ι → Space → ℝ} {B y : ℝ}
    (b : ∀ᶠ j in l, AEStronglyMeasurable (u j) (volume.restrict (ball 0 P)) ∧
      ∀ᵐ x ∂volume.restrict (ball (0:Space) P), ‖u j x‖ ≤ B)
    (w : Tendsto (fun j => ∫ x in ball (0:Space) P, u j x * (ν x * lap f x)) l (𝓝 y)) :
    Tendsto (fun j => ∫ x in ball (0:Space) P, u j x * operator f x (ν x) (δ j)) l (𝓝 y) := by
  suffices h : Tendsto (fun j => (∫ x in ball (0:Space) P, u j x * operator f x (ν x) (δ j)) -
      (∫ x in ball (0:Space) P, u j x * (ν x * lap f x))) l (𝓝 0) by
    simpa only [sub_add_cancel,zero_add] using h.add w
  apply squeeze_zero_norm' _ (show Tendsto (fun j => B*(∫ x in ball (0:Space) P,
    |operator f x (ν x) (δ j) - ν x * lap f x|)) l (𝓝 0) by
      simpa using ((strong c q).comp lim).const_mul B)
  filter_upwards [b,lim.eventually self_mem_nhdsWithin] with j u' p
  obtain ⟨a,d⟩ := integrable c q
  have i := d (δ j) p
  rw [← integral_sub (i.bdd_mul u'.1 u'.2) (a.bdd_mul u'.1 u'.2),← integral_const_mul]
  apply norm_integral_le_of_norm_le ((i.sub a).abs.const_mul B)
  filter_upwards [u'.2] with x hx
  simp only [Pi.sub_apply,← mul_sub,norm_mul]
  rw [Real.norm_eq_abs (operator _ _ _ _ - _)]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.AngleTest
