/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistPrimitive

/-! # Injectivity of vertical action and equality at a point -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

open MeasureTheory

theorem action_equal {f : ℝ → ℝ} {ρ : Plane → ℝ} {r : ℝ}
    (a : AnalyticOnNhd ℝ ρ (band f r)) (pos : ∀ q ∈ band f r, 0 < ρ q)
    {u v x : ℝ} (hu : (x,u) ∈ band f r) (hv : (x,v) ∈ band f r)
    (e : primitive ρ f (x,u) = primitive ρ f (x,v)) : u = v := by
  let U := {t : ℝ | |t-f x| < r}
  have op : IsOpen U := isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
  have cv : Convex ℝ U := by
    rw [show U = Metric.ball (f x) r by ext; simp [U,Real.dist_eq]]
    exact convex_ball _ _
  have c : ContinuousOn (fun t => ρ (x,t)) U := by
    intro t ht
    exact ((a (x,t) ht).continuousAt.comp
      (f := fun t => (x,t)) (by fun_prop)).continuousWithinAt
  let G := fun y => primitive ρ f (x,y)
  have d (t : ℝ) (ht : t ∈ U) : HasDerivAt G (ρ (x,t)) t := by
    have sub : uIcc (f x) t ⊆ U := by
      intro y hy
      change |y-f x| < r
      have b := abs_lt.mp (show |t-f x| < r from ht)
      rcases mem_uIcc.mp hy with h|h <;> rw [abs_lt] <;> constructor <;> linarith [h.1,h.2]
    exact intervalIntegral.integral_hasDerivAt_right (c.mono sub).intervalIntegrable
      (c.stronglyMeasurableAtFilter op t ht) (c.continuousAt (op.mem_nhds ht))
  have mono : StrictMonoOn G U := by
    apply strictMonoOn_of_deriv_pos cv (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [(d t (interior_subset ht)).deriv]
    exact pos (x,t) (show t ∈ U from interior_subset ht)
  exact mono.injOn hu hv e

theorem integral_hit {u v w : ℝ → ℝ} (cu : Continuous u) (cv : Continuous v)
    (cw : Continuous w) (pw : ∀ t, 0 < w t)
    (eq : (∫ t in (0:ℝ)..2*π, u t * w t) = ∫ t in (0:ℝ)..2*π, v t * w t) :
    ∃ t, u t = v t := by
  let G := fun y => (∫ t in (0:ℝ)..y, u t * w t) - ∫ t in (0:ℝ)..y, v t * w t
  have d (t) : HasDerivAt G (u t * w t - v t * w t) t :=
    (intervalIntegral.integral_hasDerivAt_right ((cu.mul cw).intervalIntegrable 0 t)
      ((cu.mul cw).stronglyMeasurableAtFilter _ _) (cu.mul cw).continuousAt).sub
      (intervalIntegral.integral_hasDerivAt_right ((cv.mul cw).intervalIntegrable 0 t)
        ((cv.mul cw).stronglyMeasurableAtFilter _ _) (cv.mul cw).continuousAt)
  have cg : Continuous G := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  have same : G 0 = G (2*π) := by simp [G,eq]
  obtain ⟨t,_,zero⟩ := exists_deriv_eq_zero two_pi_pos cg.continuousOn same
  rw [(d t).deriv] at zero
  exact ⟨t,mul_right_cancel₀ (pw t).ne' (sub_eq_zero.mp zero)⟩

end PlasmaLean.Circular.Construction.Flow.Persist
