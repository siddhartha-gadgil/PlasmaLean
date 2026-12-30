/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceExtensions

/-! # Subtracting the constant traces inside the convolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical
namespace Mollifier
variable {τ β : ℝ} {v : Device τ β} {r R M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
open InnerProductSpace
variable {x : Space} {w L : ℝ}
open Forms
namespace Residual
variable {n X Y Z : Space} {p t : ℝ}
variable {O : Set Space} {b : Surface O} {d g : Space → ℝ}
variable {A B : Space → Space} {μ : Measure Space}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {F G : Space → E} {y z : Space} {K : ℝ}


def mean (r : ℝ) (F : Space → E) (x : Space) :=
  ∫ y, density r (x-y) • F y

def error (O : Set Space) (F G : Space → E) (y z : Space) :=
  O.piecewise F G z - (G y + O.indicator (fun _ => F y-G y) z)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem norm_error (a : ∀ x z, ‖F z-F x‖ ≤ K * ‖z-x‖)
    (b : ∀ x z, ‖G z-G x‖ ≤ K * ‖z-x‖) (O : Set Space) (y z : Space) :
    ‖error O F G y z‖ ≤ K * ‖z-y‖ := by
  by_cases m : z ∈ O
  · simpa only [error,piecewise_eq_of_mem _ _ _ m,indicator_of_mem m,add_sub_cancel] using a y z
  simpa only [error,piecewise_eq_of_notMem _ _ _ m,indicator_of_notMem m,add_zero] using b y z

omit [CompleteSpace E] in
theorem convolution_integrable (a : LocallyIntegrable F volume) (h : 0 < r) (x : Space) :
    Integrable (fun y => density r (x-y) • F y) volume :=
  (compact h).convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip a
    (smooth r).continuous x

theorem mean_error (a : LocallyIntegrable (O.piecewise F G) volume)
    (m : MeasurableSet O) (h : 0 < r) (x y : Space) :
    Integrable (fun z => density r (x-z) • error O F G y z) volume ∧
    mean r (error O F G y) x =
      mean r (O.piecewise F G) x - (G y + fraction r O x • (F y-G y)) := by
  let U := fun z => density r (x-z) • O.piecewise F G z
  let V := fun z => density r (x-z) • G y
  let W := fun z => density r (x-z) • (F y-G y)
  have i : Integrable U volume := convolution_integrable a h x
  have j : Integrable V volume := (shift h x).smul_const _
  have k : Integrable W volume := (shift h x).smul_const _
  have e : (fun z => density r (x-z) • error O F G y z) =
      (fun z => U z - (V z + O.indicator W z)) := by
    ext1 z
    by_cases n : z ∈ O <;> simp [error,U,V,W,n,smul_sub]
  unfold mean
  rw [e]
  erw [integral_sub i (j.add (k.indicator m))]
  erw [integral_add j (k.indicator m),
    integral_indicator m]
  refine ⟨i.sub (j.add (k.indicator m)),?_⟩
  unfold V W
  rw [integral_smul_const,integral_sub_left_eq_self,probability h,one_smul,integral_smul_const]
  rfl

omit [CompleteSpace E] in
theorem mean_norm (h : 0 < r) (u : ∀ y, ‖x-y‖ < r → ‖F y‖ ≤ K) :
    ‖mean r F x‖ ≤ K := by
  have a : ∀ᵐ y : Space, ‖density r (x-y) • F y‖ ≤ density r (x-y) * K := by
    filter_upwards with y
    rcases lt_or_ge ‖x-y‖ r with e|e
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (nonneg h _)]
      exact mul_le_mul_of_nonneg_left (u y e) (nonneg h _)
    simp [zero h e]
  apply (norm_integral_le_of_norm_le ((shift h x).mul_const K) a).trans
  rw [integral_mul_const,integral_sub_left_eq_self,probability h,one_mul]

theorem scalar_mean (r : ℝ) (g : Space → ℝ) (x : Space) : scalar r g x = mean r g x := by
  simp [mean, scalar,mul_comm]

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
