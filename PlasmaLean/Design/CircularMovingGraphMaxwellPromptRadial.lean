/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptDirection

/-! # Averaging the initial response over the radial parameter -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open PolynomialField Vacuum Design.RationalStellarator Stress
open CoilControl.Newton Sheet
namespace Prompt

variable {U : State} {B : Space → Space} {A : ℝ → Space → Space} {i o : Face}

theorem interval_length : (volume.restrict (Ioc (0:ℝ) 1)).real univ = 1 := by
  rw [measureReal_def,Measure.restrict_apply_univ,← measureReal_def,Real.volume_real_Ioc]
  norm_num

theorem Data.rate_limit (d : Data U B i o) (a : Tests A)
    (l : i.Traces A) (r : o.Traces A) (θ : Ray) :
    Tendsto (fun t => rate B (A t) t θ + rate B (A t) t (-θ))
      (𝓝[>] 0) (𝓝 (2*(o.loss θ + i.loss θ))) := by
  obtain ⟨D,h⟩ := d.control a
  have p : Tendsto (fun t =>
      ∫ s in Ioc (0:ℝ) 1, slope B (A t) (s*t) θ + slope B (A t) (s*t) (-θ))
      (𝓝[>] 0) (𝓝 (∫ _ in Ioc (0:ℝ) 1, o.loss θ + i.loss θ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (integrable_const (D+D)) ?_
    · filter_upwards [short_time] with t ht
      exact ((radial_int d a ht.1 θ).add (radial_int d a ht.1 (-θ))).aestronglyMeasurable
    · filter_upwards [short_time] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (norm_add_le _ _).trans (add_le_add (h t ht s hs θ) (h t ht s hs (-θ)))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact d.direction a l r hs θ
  rw [integral_const,interval_length,one_smul] at p
  have h₁ := d.direction a l r (show (1:ℝ) ∈ Ioc (0:ℝ) 1 from ⟨zero_lt_one,le_rfl⟩) θ
  rw [two_mul]
  refine (p.add h₁).congr' ?_
  filter_upwards [short_time] with t ht
  rw [integral_add (radial_int d a ht.1 θ) (radial_int d a ht.1 (-θ)),one_mul,rate,rate]
  ring

theorem Data.rate_bound (d : Data U B i o) (a : Tests A) :
    ∃ R : ℝ, ∀ t ∈ Ioc (0:ℝ) 1, ∀ θ, ‖rate B (A t) t θ‖ ≤ R := by
  obtain ⟨D,h⟩ := d.control a
  refine ⟨D+D,fun t ht θ => ?_⟩
  have v := h t ht (1:ℝ) ⟨zero_lt_one,le_rfl⟩ θ
  rw [one_mul] at v
  refine (norm_add_le _ _).trans (add_le_add ?_ v)
  refine (norm_integral_le_of_norm_le_const (C:=D) ?_).trans_eq (by rw [interval_length,mul_one])
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact h t ht s hs θ

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
