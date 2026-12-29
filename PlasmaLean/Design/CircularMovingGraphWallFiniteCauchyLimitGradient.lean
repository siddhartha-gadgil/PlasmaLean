/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyLimitMesh

/-! # Spatial gradients and global bounds from coordinate words -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff


namespace Limit

variable {ι : Type} [Fintype ι] {A : Coeff ι} {f : Profile ι}
variable {T C h t s : ℝ} {x y : Space} {u : ℤ → Profile ι}

abbrev Word := List (Fin 3)

def gradient (v : Fin 3 → ℝ) : Space →L[ℝ] ℝ :=
  ∑ a, v a • EuclideanSpace.proj a

theorem gradient_apply (v : Fin 3 → ℝ) (x : Space) :
    gradient v x = ∑ a, v a * x a := by
  simp only [gradient,Fin.sum_univ_three]
  rfl

theorem gradient_coord (v : Fin 3 → ℝ) (a : Fin 3) :
    gradient v (coordVec a) = v a := by
  simp [gradient_apply]

private theorem coord_expand (x : Space) : (∑ a, x a • coordVec a) = x := by
  ext i
  simp [Pi.single_apply]

theorem recover (L : Space →L[ℝ] ℝ) : gradient (fun a => L (coordVec a)) = L := by
  ext x
  rw [gradient_apply]
  conv_rhs => rw [← coord_expand x,map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem gradient_bound {v : Fin 3 → ℝ} (p : 0 ≤ C) (b : ∀ a, |v a| ≤ C) :
    ‖gradient v‖ ≤ 3*C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
  rw [gradient_apply]
  calc
    _ ≤ ∑ _ : Fin 3, C * ‖x‖ := (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ => by
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul (b i) (PiLp.norm_apply_le x i) (norm_nonneg _) p
    _ = 3*C*‖x‖ := by simp [mul_assoc]

theorem gradient_cts : Continuous gradient := by
  unfold gradient
  fun_prop

theorem word_smooth {g : Space → ℝ} (c : ContDiff ℝ ∞ g) (w : Word) :
    ContDiff ℝ ∞ (D w g) := by
  induction w with
  | nil => exact c
  | cons a w ih =>
    rw [D]
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

def jet (u : Profile ι) (i : ι) (w : Word) := D w (fun x => u x i)

theorem jet_smooth {u : Profile ι} (c : ContDiff ℝ ∞ u) (i : ι) (w : Word) :
    ContDiff ℝ ∞ (jet u i w) :=
  word_smooth (contDiff_pi.mp c i) w

theorem jet_deriv {u : Profile ι} (c : ContDiff ℝ ∞ u) (i : ι) (w : Word) (x : Space) :
    HasFDerivAt (jet u i w) (gradient (fun a => jet u i (a::w) x)) x := by
  change HasFDerivAt _ (gradient (fun a => fderiv ℝ (jet u i w) x (coordVec a))) _
  rw [recover]
  exact ((jet_smooth c i w).differentiable (by simp) x).hasFDerivAt

theorem jet_distance {u : Profile ι} (c : ContDiff ℝ ∞ u) (i : ι) (w : Word)
    (p : 0 ≤ C) (b : ∀ a x, |jet u i (a::w) x| ≤ C) (x y : Space) :
    |jet u i w x - jet u i w y| ≤ 3*C*‖x-y‖ :=
  Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (jet_deriv c i w z).hasFDerivWithinAt)
    (fun z _ => gradient_bound p (fun a => b a z)) convex_univ
    (Set.mem_univ y) (Set.mem_univ x)

end Limit
end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
