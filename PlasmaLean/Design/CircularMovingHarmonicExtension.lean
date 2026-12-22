/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingHarmonicBounds

/-! # Uniform Taylor bounds for bounded harmonic functions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PlasmaLean.Circular.Construction.Flow.Cauchy

namespace HarmonicLift
open ContinuousMultilinearMap

open InnerProductSpace

open scoped NNReal ENNReal
def liftCLM : Space →L[ℝ] Vector3 :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (EuclideanSpace.proj i)

theorem lift_le (v : Space) : ‖liftVector v‖ ≤ ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  simp only [liftVector,Complex.norm_real]
  exact PiLp.norm_apply_le v i


theorem extension {u : Space → ℝ} {x : Space} {R M : ℝ}
    (hu : HarmonicOnNhd u (ball x R)) (hm : ∀ y ∈ ball x R, ‖u y‖ ≤ M)
    (hr : 0 < R) : ∃ F : Vector3 → ℂ, AnalyticOnNhd ℂ F (ball (liftVector x) (R/1000)) ∧
    (∀ z ∈ ball (liftVector x) (R/1000), ‖F z‖ ≤ 2*M) ∧
    ∀ y ∈ ball x (R/1000), F (liftVector y) = (u y : ℂ) := by
  let p := series u x
  let r : ℝ≥0 := ⟨R/500, by positivity⟩
  have pr : 0 < r := by exact_mod_cast (show (0:ℝ) < r by change 0 < R/500; positivity)
  have rad : (r : ℝ≥0∞) ≤ p.radius := p.le_radius_of_bound M (bound hu hm hr)
  have zero : HasFPowerSeriesOnBall p.sum p 0 (r : ℝ≥0∞) := by
    refine ⟨rad, by positivity, fun {y} hy => ?_⟩
    rw [zero_add]
    exact p.hasSum (eball_subset_eball rad hy)
  let F : Vector3 → ℂ := fun z => p.sum (z - liftVector x)
  have tr : HasFPowerSeriesOnBall F p (liftVector x) (r : ℝ≥0∞) := by
    simpa only [zero_add] using zero.comp_sub (liftVector x)
  have incl : ball (liftVector x) (R/1000) ⊆ eball (liftVector x) (r : ℝ≥0∞) := by
    rw [eball_coe]
    exact ball_subset_ball (show R/1000 ≤ R/500 by linarith)
  have an : AnalyticOnNhd ℂ F (ball (liftVector x) (R/1000)) :=
    fun _ hz => tr.analyticAt_of_mem (incl hz)
  refine ⟨F,an,?_,?_⟩
  · intro z hz
    have geom := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_right M
    norm_num at geom
    apply (tr.hasSum_sub (incl hz)).norm_le_of_bounded geom
    intro n
    refine ((p n).le_opNorm _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [mem_ball,dist_eq_norm] at hz
    calc
      _ ≤ ‖p n‖ * ((1/2)*(R/500))^n := by gcongr; linarith
      _ = (1/2)^n * (‖p n‖ * (R/500)^n) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (bound hu hm hr n) (by positivity)
  have sub : MapsTo liftVector (ball x (R/1000)) (ball (liftVector x) (R/1000)) := by
    intro y hy
    rw [mem_ball,dist_eq_norm] at hy ⊢
    rw [show liftVector y - liftVector x = liftVector (y-x) from (map_sub liftCLM y x).symm]
    exact (lift_le _).trans_lt hy
  have af : AnalyticOnNhd ℝ (F ∘ liftVector) (ball x (R/1000)) :=
    fun y hy => ((an _ (sub hy)).restrictScalars (𝕜 := ℝ)).comp (liftCLM.analyticAt y)
  have au : AnalyticOnNhd ℝ (fun y => (u y : ℂ)) (ball x (R/1000)) :=
    fun y hy => (Complex.ofRealCLM.analyticAt _).comp
      (hu y (ball_subset_ball (by linarith) hy)).analyticAt
  suffices same : F ∘ liftVector =ᶠ[𝓝 x] fun y => (u y : ℂ) from
    fun _ hy => af.eqOn_of_preconnected_of_eventuallyEq au
      (convex_ball x _).isPreconnected (mem_ball_self (by positivity)) same hy
  obtain ⟨q,t,hq⟩ := (hu x (mem_ball_self hr)).analyticAt
  filter_upwards [eball_mem_nhds x hq.r_pos, ball_mem_nhds x (show 0 < R/1000 by positivity)]
    with y hy h
  apply (tr.hasSum_sub (incl (sub h))).unique
  refine (Complex.ofRealCLM.hasSum (hq.hasSum_sub hy)).congr_fun ?_
  intro n
  simp only [Complex.ofRealCLM_apply, p, series,
    show liftVector y - liftVector x = liftVector (y-x) from (map_sub liftCLM y x).symm,
    liftJet_diag, _root_.smul_apply, smul_eq_mul,
    hq.iteratedFDeriv_eq_sum_of_completeSpace]
  simp [Fintype.card_perm, nsmul_eq_mul, Nat.factorial_ne_zero]

end HarmonicLift
end Persist
end PlasmaLean.Circular.Construction.Flow
