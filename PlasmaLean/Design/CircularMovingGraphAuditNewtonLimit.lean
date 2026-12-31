/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNewtonRun
public import PlasmaLean.Design.CircularIterationLimit

/-! # The limit curve and translation identity throughout the half-strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open RotationSeries

namespace NewtonAudit

variable {V : Set Angles} {P : Angles → Angles} {ρ : Angles → ℂ}
  {X₀ X Z : ℂ → Angles} {Ω b₀ w s σ m c ε C e d a : ℝ}

/-- Take the limit on the full open half-strip. The return is evaluated
only where it is continuous, using the original uniform tube hypothesis. -/
theorem Plan.limit (plan : Plan w σ ε C e d a) (ps : 0 < σ) (pw : 0 < w)
    (g : Uniform V P ρ X₀ Ω b₀ σ m s) (le : w ≤ b₀) (near : Near X X₀ w (σ/2))
    {F : ℕ → ℂ → Angles} (stage : ∀ n, Stage P X Ω w s e d a n (F n))
    (move : ∀ n, ∀ z : ℂ, |z.im| < w/2 → ‖F (n+1) z-F n z‖ ≤ cut a n/2) :
    ∃ Y : ℂ → Angles, StripCurve Y (w/2) ∧ Near Y X (w/2) (2*a) ∧ Near Y X₀ (w/2) σ ∧
      ∀ z : ℂ, |z.im| < w/2 → Y z ∈ V ∧ P (Y z) = Y (z+Ω) := by
  have su : Summable (fun n => cut a n/2) :=
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left a).div_const 2
  have sub (n : ℕ) := (plan.widths n).1
  obtain ⟨Y,lim⟩ := strip_limit su
    (fun n z hz => (stage n).curve.hol z (hz.trans_le (sub n))) move
  have hw := half_pos pw
  have y : StripCurve Y (w/2) := by
    refine ⟨fun z hz => (lim z hz).1,?_,?_⟩
    · intro t
      have l := (lim t (by simpa)).2.1
      have r₁ := Complex.continuous_im.continuousAt.tendsto.comp ((continuous_fst.tendsto _).comp l)
      have r₂ := Complex.continuous_im.continuousAt.tendsto.comp ((continuous_snd.tendsto _).comp l)
      exact ⟨tendsto_nhds_unique r₁ (tendsto_const_nhds.congr'
        (Eventually.of_forall fun n => ((stage n).curve.real t).1.symm)),
        tendsto_nhds_unique r₂ (tendsto_const_nhds.congr'
          (Eventually.of_forall fun n => ((stage n).curve.real t).2.symm))⟩
    intro z hz
    exact tendsto_nhds_unique (lim (z+2*π) (by simpa)).2.1
      (((lim z hz).2.1.add_const _).congr' (Eventually.of_forall fun n =>
        ((stage n).curve.degree z (hz.trans_le (sub n))).symm))
  have bd (z : ℂ) (hz : |z.im| < w/2) :
      ‖Y z-X z‖ ≤ a ∧ ‖deriv Y z-deriv X z‖ ≤ a := by
    have hl (n : ℕ) : a - cut a n ≤ a := sub_le_self _ (by
      have := plan.pos
      unfold cut
      positivity)
    have u (n : ℕ) := (stage n).bounds z (hz.trans_le (sub n))
    obtain ⟨_,lp,ld⟩ := lim z hz
    exact ⟨le_of_tendsto (lp.sub_const _).norm (Eventually.of_forall fun n => (u n).1.trans (hl n)),
      le_of_tendsto (ld.sub_const _).norm (Eventually.of_forall fun n => (u n).2.1.trans (hl n))⟩
  have ny := near.middle (by linarith : w/2 ≤ w) plan.pos plan.close bd
  refine ⟨Y,y,⟨a,a,plan.pos,plan.pos,by linarith,bd⟩,ny,?_⟩
  intro z hz
  have wide : Near Y X₀ (w/2) (2*σ) := by
    obtain ⟨i,j,pi,pj,r,vals⟩ := ny
    exact ⟨i,j,pi,pj,by linarith,vals⟩
  obtain ⟨mem,patch⟩ := (g.bound Y _ hw (by linarith) y wide).1 z hz _ (Metric.mem_ball_self ps)
  have res : Tendsto (fun n => P (F n z) - F n (z+Ω)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ((stage n).bounds z (hz.trans_le (sub n))).2.2) ?_
    simpa only [mul_zero] using (errorAt_zero e).const_mul s
  have lp := patch.dp.continuousAt.tendsto.comp (lim z hz).2.1
  have lt := (lim (z+Ω) (by simpa)).2.1
  exact ⟨mem,sub_eq_zero.mp (tendsto_nhds_unique (lp.sub lt) res)⟩

end NewtonAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
