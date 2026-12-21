/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyMajor
public import PlasmaLean.Design.CircularCauchyTerm
public import PlasmaLean.Design.CircularCauchySum

/-! # The convergent Cauchy series solves the transverse evolution equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Cauchy

open Metric

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
variable {A : U → (U →L[ℂ] V) →L[ℂ] V} {f : U → V} {x : U}
variable {r M : ℝ}

omit [CompleteSpace V] in
theorem initial (A : U → (U →L[ℂ] V) →L[ℂ] V) (f : U → V) (x : U) :
    solution A f (x,0) = f x := by
  unfold solution
  rw [tsum_eq_single 0]
  · simp [term,iterate]
  · intro n hn
    simp [term,zero_pow hn]

theorem Data.solve (h : Data A f x r M) {p : U × ℂ}
    (hp : p ∈ ball (x,0) (radius r M/2)) :
    DifferentiableAt ℂ (solution A f) p ∧
    fderiv ℂ (solution A f) p (0,1) =
      A p.1 ((fderiv ℂ (solution A f) p).comp (ContinuousLinearMap.inl ℂ U ℂ)) := by
  have inside (z : U × ℂ) (hz : z ∈ ball (x,0) (radius r M)) : z.1 ∈ ball x (2*r) :=
    ball_subset_ball (by linarith [h.rad]) (h.inside hz).1
  have q := inside p (ball_subset_ball (by linarith [h.positive]) hp)
  have su := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right M
  obtain ⟨sm,d⟩ := sum_derivative (F := term A f) h.positive su
    (fun n z hz => term_analytic (h.coeff _ (inside z hz)) (h.init _ (inside z hz)) n) h.major hp
  refine ⟨d.differentiableAt,?_⟩
  let L := ContinuousLinearMap.apply ℂ V ((0,1) : U × ℂ)
  let T := (A p.1).comp ((ContinuousLinearMap.compL ℂ U (U × ℂ) V).flip
    (ContinuousLinearMap.inl ℂ U ℂ))
  unfold solution
  rw [d.fderiv]
  change L _ = T _
  rw [L.map_tsum sm,T.map_tsum sm,(sm.mapL L).tsum_eq_zero_add]
  have a := h.coeff _ q
  have b := h.init _ q
  rw [show L (fderiv ℂ (term A f 0) p) = 0 from term_zero a b,zero_add]
  exact tsum_congr (fun n => term_step a b n)

end Cauchy

end PlasmaLean.Circular.Construction.Flow
