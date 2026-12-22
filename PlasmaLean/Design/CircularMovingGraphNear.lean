/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphFlow

/-! # Nearby pinned launches stay inside the common travel charts -/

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


open Travel


open CoilControl RotationSeries

theorem PinnedStrip.chart_near {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    {d : SectionWitness F R z ι} {T : Plane → Plane} {H : ℝ ≃o ℝ} {f : ℝ → ℝ}
    {x γ r b D δ ρ α : ℝ} {Y : ℝ → ℂ → Angles} {O : Set Point}
    (pin : PinnedStrip T H f (offset d x) γ r b D δ Y)
    (pg : 0 < γ) (pd : 0 < δ) (pb : 0 < b) (pr : 0 < ρ) (pa : 0 < α)
    (fx : x ∈ retained γ 3) (ix : |x-ι| < 1/4)
    (ah : AnalyticOnNhd ℝ (fun t => H t) univ)
    (low : ∀ t, deriv (fun u => H u) t ∈ Icc (1/4:ℝ) 3)
    (cover : ∀ s t : ℝ, |s| ≤ π → |t-H 0| ≤ 3*((|ι|+1)*π+π) →
      ball (emb (s,t,f t)) ρ ⊆ O) :
    ∃ a : ℝ, 0 < a ∧ a ≤ α ∧ ∀ y ∈ threeWindow γ a x,
      (|offset d y-offset d x| < δ ∧ offset d y/(2*π) ∈ retained γ 6) ∧
      |y| ≤ |ι|+1 ∧ ∀ q ∈ box, ball ((q.2:ℂ),sweepArg d Y y (embedPoint q)) (ρ/2) ⊆ O := by
  have near : ∀ᶠ y in 𝓝 x, |offset d y-offset d x| < δ ∧
      D*|offset d y-offset d x| < ρ/2 ∧ |y| < |ι|+1 ∧ |y-x| < α := by
    have a : Continuous (fun y => |offset d y-offset d x|) := by unfold offset; fun_prop
    exact (a.continuousAt.eventually (gt_mem_nhds (by simpa using pd))).and
      (((continuous_const.mul a).continuousAt.eventually
        (gt_mem_nhds (show D*|offset d x-offset d x| < ρ/2 by simpa using half_pos pr))).and
        ((continuous_abs.continuousAt.eventually (gt_mem_nhds
          (show |x| < |ι|+1 by linarith [abs_sub_abs_le_abs_sub x ι]))).and
        ((continuous_id.sub continuous_const).abs.continuousAt.eventually
          (gt_mem_nhds (show |x-x| < α by simpa using pa)))))
  obtain ⟨w,pw,sub⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨min α (w/2),by positivity,min_le_left _ _,?_⟩
  intro y hy
  have m : |y-x| ≤ w/2 := hy.2.trans (min_le_right _ _)
  obtain ⟨l,v,n,_⟩ := sub (show y ∈ ball x w by rw [mem_ball,Real.dist_eq]; linarith)
  have fy := offset_six d pg hy.1
  refine ⟨⟨l,fy⟩,n.le,?_⟩
  intro q hq
  let t := y*q.2-q.1
  have bq : |q.2| ≤ π := abs_le.mpr hq.2
  have bt : |t| ≤ (|ι|+1)*π+π := by
    refine (abs_sub _ _).trans (add_le_add ?_ (abs_le.mpr hq.1))
    rw [abs_mul]
    exact mul_le_mul n.le bq (abs_nonneg _) (by positivity)
  have ht := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => (ah u trivial).differentiableAt)
    (fun u _ => by rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [(low u).1])]; exact (low u).2)
    (mem_univ (0:ℝ)) (mem_univ t)
  simp only [Real.norm_eq_abs,sub_zero] at ht
  apply Subset.trans _ (cover q.2 (H t) bq (ht.trans (by linarith)))
  have re := (pin.2.1 _ ⟨by simpa using pd,offset_six d pg fx⟩).1.2.1 t
  have eq : Y (offset d x) t = embedPoint (H t,f (H t)) := by
    rw [← pin.1 t]
    apply Prod.ext <;> apply Complex.ext <;> simp [embedPoint,traceReal,re.1,re.2]
  have ne := pin.2.2 _ ⟨by simpa using pd,offset_six d pg fx⟩ _ ⟨l,fy⟩
    (t:ℂ) (by simpa using pb)
  have dist' : dist ((q.2:ℂ),sweepArg d Y y (embedPoint q)) (emb (q.2,H t,f (H t))) < ρ/2 := by
    rw [Prod.dist_eq]
    simp only [sweepArg,emb,dist_self]
    rw [show (y:ℂ)*(embedPoint q).2-(embedPoint q).1 = (t:ℂ) by simp [t,embedPoint],← eq]
    exact max_lt (half_pos pr) (by rw [dist_eq_norm]; exact ne.trans_lt v)
  intro z hz
  exact mem_ball.mpr ((dist_triangle z _ _).trans_lt (by linarith [mem_ball.mp hz]))

end Persist
end PlasmaLean.Circular.Construction.Flow
