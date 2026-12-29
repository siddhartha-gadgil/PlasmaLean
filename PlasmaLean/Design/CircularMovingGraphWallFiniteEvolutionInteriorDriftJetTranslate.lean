/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftUniformSolution

/-! # Eulerian spatial derivatives in translated coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Drift

open Hyperbolic Interior

variable {φ : Space → ℝ} {B : Space → Space} {I : Set ℝ} {D E Ω : Set Space}
    {c x : Space} {t τ L ε : ℝ} {P : ℝ → Space ≃ₜ Space}

/-- Translation covariance, including points where there is no
derivative. This lets us compare the ambient representatives without
imposing higher regularity on their extension through a sheet. -/
theorem shift_D (f : Space → ℝ) (x d : Space) :
    fderiv ℝ (fun y => f (y+d)) x = fderiv ℝ f (x+d) := by
  by_cases h : DifferentiableAt ℝ f (x+d)
  · exact (h.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const d)).fderiv
  have b : ¬ DifferentiableAt ℝ (fun y => f (y+d)) x := by
    intro k
    have r : DifferentiableAt ℝ (fun y => f (y+d)) (x+d-d) := by simpa
    have l := r.comp (f := fun y => y-d) (x+d) (differentiableAt_id.sub_const d)
    exact h (by simpa [Function.comp_def] using l)
  rw [fderiv_zero_of_not_differentiableAt b,fderiv_zero_of_not_differentiableAt h]

theorem shift_jet (f : Profile MHD.Index) (i : MHD.Index) (w : Limit.Word) (x d : Space) :
    Limit.jet f i w (x+d) = Limit.jet (fun y => f (y+d)) i w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    have j : Limit.jet (fun y => f (y+d)) i w = fun y => Limit.jet f i w (y+d) :=
      funext fun y => (ih y).symm
    change fderiv ℝ (Limit.jet f i w) (x+d) (coordVec a) =
      fderiv ℝ (Limit.jet (fun y => f (y+d)) i w) x (coordVec a)
    rw [j,shift_D]

theorem jet_constant (f g : Profile MHD.Index) (i : MHD.Index) (u : ℝ)
    (k : ∀ x, f x i = g x i + u) (w : Limit.Word) (x : Space) :
    |Limit.jet f i w x - Limit.jet g i w x| ≤ |u| := by
  cases w with
  | nil =>
    change |f x i - g x i| ≤ |u|
    rw [k,add_sub_cancel_left]
  | cons a w =>
    have j (v : Limit.Word) (j : v ≠ []) : Limit.jet f i v = Limit.jet g i v := by
      induction v with
      | nil => exact (j rfl).elim
      | cons b v ih =>
        funext y
        change fderiv ℝ (Limit.jet f i v) y (coordVec b) =
          fderiv ℝ (Limit.jet g i v) y (coordVec b)
        by_cases l : v = []
        · subst v
          have e : Limit.jet f i [] = fun z => Limit.jet g i [] z + u := funext k
          rw [e,fderiv_add_const]
        rw [ih l]
    rw [j _ (by simp),sub_self,abs_zero]
    exact abs_nonneg _

theorem moving_jet (B : Space → Space) (c x : Space) (i : MHD.Index)
    (w : Limit.Word) (t : ℝ) :
    |Limit.jet (MHD.launch (fun _ => c) B) i w x - Limit.jet (MHD.quiet B t) i w x| ≤ ‖c‖ := by
  suffices h : ∃ u : ℝ, |u| ≤ ‖c‖ ∧
      ∀ y, MHD.launch (fun _ => c) B y i = MHD.quiet B t y i + u by
    obtain ⟨u,p,k⟩ := h
    exact (jet_constant _ _ _ u k w x).trans p
  rcases i with i | i | i
  · exact ⟨0,by simp,fun _ => (add_zero _).symm⟩
  · refine ⟨c i,?_,fun _ => (zero_add _).symm⟩
    exact PiLp.norm_apply_le c i
  exact ⟨0,by simp,fun _ => (add_zero _).symm⟩

end Drift

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
