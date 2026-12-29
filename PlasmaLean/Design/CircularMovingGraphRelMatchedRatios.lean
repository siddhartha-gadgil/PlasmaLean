/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMixture

/-! # One relative tolerance for all momentum scales of a mixture -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species

variable {q Rₘ l P : ℝ} {J : Space} {S : Space →ₗ[ℝ] Space}

namespace Mixture

variable (a : Mixture)

theorem ratios (hq : 0 < q) (Rₘ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ l ∈ Icc (0:ℝ) 1, let k := a.moments l
      16*k.total*Rₘ^2 ≤ M*k.Q ∧ 8*Rₘ*(2*k.AE+k.AD)*k.total ≤ M*(q*k.determinant) := by
  have p : Continuous (fun l => 16*(a.moments l).total*Rₘ^2 / (a.moments l).Q) :=
    ((continuous_const.mul a.smooth_total.continuous).mul continuous_const).div
      a.smooth_quad.continuous (fun l => (a.moments l).quad.ne')
  have r : Continuous (fun l =>
      8*Rₘ*(2*A a.E.law + A a.D.law)*(a.moments l).total / (q*(a.moments l).determinant)) :=
    (continuous_const.mul a.smooth_total.continuous).div
      (continuous_const.mul a.smooth_det.continuous)
      (fun l => (mul_pos hq (a.moments l).invertible).ne')
  have c := isCompact_Icc (a:=(0:ℝ)) (b:=1)
  obtain ⟨U,u⟩ := c.exists_bound_of_continuousOn p.continuousOn
  obtain ⟨V,v⟩ := c.exists_bound_of_continuousOn r.continuousOn
  refine ⟨max 1 (max U V),one_pos.trans_le (le_max_left _ _),?_⟩
  intro l hl k
  refine ⟨(div_le_iff₀ k.quad).mp ?_,(div_le_iff₀ (mul_pos hq k.invertible)).mp ?_⟩
  · exact (le_abs_self _).trans ((u l hl).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  exact (le_abs_self _).trans ((v l hl).trans
    ((le_max_right _ _).trans (le_max_right _ _)))

def Solves (q l P Rₘ : ℝ) (J : Space) (S : Space →ₗ[ℝ] Space) :=
  let k := a.moments l
  Realizes k q l P Rₘ J S (k.count l (P + thirdTrace S))
    (k.deuteron q l J) (k.electron q l J) (k.adjust weights l) (axes S)

theorem uniform (hq : 0 < q) (hr : 0 ≤ Rₘ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ ∀ l ∈ Ioc (0:ℝ) 1, ∀ P : ℝ, 0 ≤ P →
      ∀ (J : Space) (S : Space →ₗ[ℝ] Space),
      (∀ X, |⟪S X,X⟫| ≤ η * P * ‖X‖^2) → l*‖J‖ ≤ η*P → a.Solves q l P Rₘ J S := by
  obtain ⟨M,m,h⟩ := a.ratios hq Rₘ
  obtain ⟨η,p,g⟩ := tolerance m
  refine ⟨min η (1/2),lt_min p (by norm_num),min_le_right _ _,?_⟩
  intro l hl P hp J S b j
  obtain ⟨d,z⟩ := h l ⟨hl.1.le,hl.2⟩
  have e := mul_le_mul_of_nonneg_right (min_le_left η (1/2)) hp
  exact g _ hq hl.1 hp hr d z (fun X =>
    (b X).trans (mul_le_mul_of_nonneg_right e (sq_nonneg _))) (j.trans e)

end Mixture

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
