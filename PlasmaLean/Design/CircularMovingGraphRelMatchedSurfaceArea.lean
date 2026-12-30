/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedSurfaceBound

/-! # Quadratic small-ball area bounds for the physical device -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank
namespace Mollifier
variable {O : Set Space} {x y n : Space} {d : Space → ℝ} {R K : ℝ}
  {b : Surface O}
variable {r : ℝ}

theorem Level.probe_integrable (g : Level b d) (x n : Space) (r : ℝ) :
    Integrable (fun y => ⟪gradient d y,n⟫ * probe x r y) (areaMeasure b) := by
  simp only [inner_gradient_left]
  have c := ((g.smooth.continuous_fderiv (by norm_num)).clm_apply
    (continuous_const (y:=n))).mul (probe_smooth x r).continuous
  exact c.integrable_of_hasCompactSupport
    (((g.compact.fderiv ℝ).comp_left (g:=fun A => A n) rfl).mul_right)

theorem Level.area_estimate (g : Level b d) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r ∈ Ioc (0:ℝ) ε, ∀ x : Space,
      (areaMeasure b).real (closedBall x r) ≤ C * r^2 := by
  obtain ⟨C,c,u⟩ := g.probe_bound
  obtain ⟨ε,p,a⟩ := g.aligned
  let k := (1/2) * expNegInvGlue (3/4)
  have pk : 0 < k := mul_pos (by norm_num) (expNegInvGlue.pos_of_pos (by norm_num))
  refine ⟨ε,C/k,p,by positivity,?_⟩
  intro r m x
  by_cases j : (closedBall x r ∩ frontier O).Nonempty
  · obtain ⟨n,t,h⟩ := a r m.2 x j
    let φ := (closedBall x r).indicator (fun _ => k)
    have l : Integrable φ (areaMeasure b) :=
      (integrable_const _).indicator measurableSet_closedBall
    have i : ∀ᵐ y ∂areaMeasure b, φ y ≤ ⟪gradient d y,n⟫ * probe x r y := by
      filter_upwards [g.support] with y hy
      unfold φ
      by_cases b₁ : y ∈ closedBall x r
      · have z := h y hy (closedBall_subset_closedBall (by linarith [m.1]) b₁)
        rw [indicator_of_mem b₁]
        exact mul_le_mul z (probe_low m.1 b₁) (expNegInvGlue.nonneg _)
          (by linarith)
      rw [indicator_of_notMem b₁]
      by_cases b₂ : y ∈ closedBall x (2*r)
      · exact mul_nonneg (by linarith [h y hy b₂]) (probe_nonneg _ _ _)
      rw [probe_zero m.1 b₂,mul_zero]
    have v := (integral_mono_ae l (g.probe_integrable x n r) i).trans (u x n t r m.1)
    unfold φ at v
    rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul] at v
    rwa [div_mul_eq_mul_div,le_div_iff₀ pk]
  have z : areaMeasure b (closedBall x r) = 0 :=
    (measure_eq_zero_iff_ae_notMem).mpr (g.support.mono fun y hy i => j ⟨y,i,hy⟩)
  rw [Measure.real,z,ENNReal.toReal_zero]
  positivity

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
