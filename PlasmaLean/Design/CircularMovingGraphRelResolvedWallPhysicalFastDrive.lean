/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInverse
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRead

/-! # The electric contribution is an angular dipole -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

def gradient (P r : ℝ) := 2*deriv Real.smoothTransition (r^2-P^2)

theorem gradient_cont (P : ℝ) : Continuous (gradient P) := by
  have c := (Real.smoothTransition.contDiff (n:=1)).continuous_deriv le_rfl
  unfold gradient
  fun_prop

theorem gradient_zero {P r : ℝ} (h : P^2 + 1 < r^2) : gradient P r = 0 := by
  have e : Real.smoothTransition =ᶠ[𝓝 (r^2-P^2)] fun _ => (1:ℝ) :=
    (lt_mem_nhds (show 1 < r^2-P^2 by linarith)).mono
      fun _ h => Real.smoothTransition.one_of_one_le (le_of_lt h)
  rw [gradient,e.deriv_eq,deriv_const,mul_zero]

/-- Velocity-weighted derivative bound, supported in a fixed radial shell. -/
theorem gradient_bound (P : ℝ) :
    ∃ C > (0:ℝ), ∀ r ≥ (0:ℝ), ‖gradient P r‖ * r ≤ C := by
  let g := fun r => gradient P r * r
  obtain ⟨C,e⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=|P|+1)).exists_bound_of_continuousOn
    (f:=g) ((gradient_cont P).mul continuous_id).continuousOn
  refine ⟨|C|+1,by positivity,fun r h => ?_⟩
  by_cases u : r ≤ |P| + 1
  · have c := e r ⟨h,u⟩
    rw [show g r = gradient P r * r from rfl,norm_mul,Real.norm_of_nonneg h] at c
    linarith [le_abs_self C]
  · have l : P^2 + 1 < r^2 := by
      nlinarith [abs_nonneg P,sq_abs P]
    rw [gradient_zero l,norm_zero,zero_mul]
    positivity

variable (q : Fin 6 → ℝ) (P : ℝ) (E : Flight.Field)

def drive (t : ℝ) (z : Phase) :=
  gradient P ‖z.2.2‖ * q z.2.1 * ⟪E.val t z.1,z.2.2⟫

theorem drive_cont (t : ℝ) : Continuous (drive q P E t) := by
  have e : Continuous (E.val t) := E.cont.comp (continuous_const.prodMk continuous_id)
  exact (((gradient_cont P).comp continuous_snd.snd.norm).mul
    ((continuous_of_discreteTopology : Continuous q).comp continuous_snd.fst)).mul
    ((e.comp continuous_fst).inner continuous_snd.snd)

theorem drive_bound {C : ℝ}
    (b : ∀ r ≥ (0:ℝ), ‖gradient P r‖ * r ≤ C) (t : ℝ) (z : Phase) :
    ‖drive q P E t z‖ ≤ C * ‖q‖ * ‖E.val t z.1‖ := by
  rw [drive,norm_mul,norm_mul]
  apply (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)).trans
  rw [show ∀ a b c d : ℝ, a*b*(c*d) = (a*d)*b*c from by intros; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (b _ (norm_nonneg _))
    (norm_le_pi_norm q _) (norm_nonneg _) (by simpa using b 0 le_rfl)) (norm_nonneg _)


/-- Differentiating a radial test along the full Lorentz trajectory removes
the magnetic term exactly. -/
theorem drive_path (m : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (D : Flight.Field)
    (s : ℝ) (z : Phase) (t : ℝ) :
    HasDerivAt (fun u => cut P (Species.run m q pm E D s u z))
      (drive q P E t (Species.run m q pm E D s t z)) t := by
  have a := (Flight.work (q z.2.1) E D (pm z.2.1) s t (z.1,z.2.2)).sub_const (P^2)
  have b := ((Real.smoothTransition.contDiff (n:=1)).differentiable (by simp)).differentiableAt
    (x:=‖(Species.run m q pm E D s t z).2.2‖^2-P^2)
  refine (b.hasDerivAt.comp t a).congr_deriv ?_
  unfold drive gradient Species.run
  dsimp only
  rw [real_inner_comm]
  ring

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
