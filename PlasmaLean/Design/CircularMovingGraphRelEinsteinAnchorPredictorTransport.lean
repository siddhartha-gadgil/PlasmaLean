/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorPredictorInverse

/-! # Secants at a common new angle after a holomorphic phase correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

namespace Predictor

variable {s b γ σ L A B T r h E J : ℝ} {d e : Data} {Q : Newton.Angular}
variable {w : ℝ} {i j : Newton.Angular}

theorem Loss.inverse_gap (loss : Loss b γ σ)
    (u : d.OnStrip b s A) (v : e.OnStrip b s B)
    (twist : StripFunction s L Q) (room : 2*σ < s) (near : d.Near e b s T)
    (a : Inverse d b Q (s-σ-σ) r i) (c : Inverse e b Q (s-σ-σ) r j)
    (pr : size γ σ L A ≤ r) (sm : r < (s-σ-σ)/8) (half : r ≤ 1/2)
    (pe : size γ σ L T ≤ E)
    {z : Newton.Angles} (hz : z ∈ Newton.strip ((s-σ-σ)/2)) :
    ‖lift j z - lift i z‖ ≤ 2 * E := by
  have ps : 0 < s-σ-σ := by linarith
  have sub := inside ps sm hz
  have ai := a.close z hz
  have cj := c.close z hz
  have bound (x) (hx : x ∈ closedBall z r) : ‖fderiv ℂ (d.phase b Q) x‖ ≤ 1/2 :=
    (loss.extent u twist room (sub hx)).2.2.trans (pr.trans half)
  have diff := (convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (loss.shifted u twist room).hol x (sub hx)) bound ai cj
  have same := (loss.separation u v twist room near (sub cj)).2.1.trans pe
  have id : j z-i z = -(e.phase b Q (lift j z) - d.phase b Q (lift i z)) := by
    have hj : j z + e.phase b Q (lift j z) = z.1 := c.right z hz
    have hi : i z + d.phase b Q (lift i z) = z.1 := a.right z hz
    linear_combination hj-hi
  have k := (norm_sub_le_norm_sub_add_norm_sub _ (d.phase b Q (lift j z)) _).trans
    (add_le_add same diff)
  have eq : ‖lift j z - lift i z‖ =
      ‖e.phase b Q (lift j z) - d.phase b Q (lift i z)‖ := by
    simp [lift,Prod.norm_def,id]
    exact norm_sub_rev _ _
  linarith only [eq,k]

/-- The line Cauchy bound on an angular strip does not use periodicity.
This variant of Newton.cauchy_strip applies to a representative before
the seam identities have been established. -/
theorem line_bound {f : Newton.Angular} (p : 0 < w)
    (hol : ∀ z ∈ Newton.strip w, DifferentiableAt ℂ f z)
    (bd : ∀ z ∈ Newton.strip w, ‖f z‖ ≤ A)
    (z : Newton.Angles) (hz : z ∈ Newton.strip (w-w/4)) :
    ‖fderiv ℂ f z‖ ≤ A/(w/4) := by
  have m : 0 ≤ A := (norm_nonneg _).trans (bd 0 (by simp [Newton.strip,p]))
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let F (t : ℂ) := z + t • v
  have dF (t : ℂ) : HasDerivAt F v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add z
  have sub (t : ℂ) (ht : t ∈ closedBall (0:ℂ) (w/4)) : F t ∈ Newton.strip w := by
    apply strip_add hz
    rw [norm_smul,hv,mul_one]
    simpa only [mem_closedBall,dist_zero_right] using ht
  have diff : DifferentiableOn ℂ (f ∘ F) (closedBall 0 (w/4)) :=
    fun t ht => ((hol _ (sub t ht)).comp t (dF t).differentiableAt).differentiableWithinAt
  have e := ((hol _ (sub 0 (mem_closedBall_self (by positivity)))).hasFDerivAt.comp_hasDerivAt
    0 (dF 0)).deriv
  rw [show F 0 = z by simp [F] ] at e
  rw [← e]
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
    ⟨diff.mono ball_subset_closedBall,diff.continuousOn.mono closure_ball_subset_closedBall⟩
    (fun t ht => bd _ (sub t (sphere_subset_closedBall ht)))

theorem transport {f g : Newton.Angular} (p : 0 < w)
    (hol : ∀ z ∈ Newton.strip w, DifferentiableAt ℂ f z)
    (bd : ∀ z ∈ Newton.strip w, ‖f z‖ ≤ A)
    (gap : ∀ z ∈ Newton.strip w, ‖g z-f z‖ ≤ B)
    (sm : r < w/8) {z x y : Newton.Angles} (hz : z ∈ Newton.strip (w/2))
    (hx : x ∈ closedBall z r) (hy : y ∈ closedBall z r) (k : ‖y-x‖ ≤ 2*E) :
    ‖g y-f x‖ ≤ B + (A/(w/4))*(2*E) := by
  have m : 0 ≤ A := (norm_nonneg _).trans (bd 0 (by simp [Newton.strip,p]))
  have diff := (convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le
    (fun t ht => hol _ (inside p sm hz ht))
    (fun t ht => line_bound p hol bd t (interior p sm hz ht)) hx hy
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f y) _).trans
    (add_le_add (gap _ (inside p sm hz hy)) (diff.trans (mul_le_mul_of_nonneg_left k (by positivity))))

end Predictor

end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
