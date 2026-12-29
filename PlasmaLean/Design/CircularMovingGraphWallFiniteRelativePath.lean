/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionConservation

/-! # Straight paths between two small lifts of the same interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Relative

open WallVacuum

variable {D W O : Set Space} {B V X Y Z L : Space → Space} {Φ χ : Space ≃ₜ Space}
    {U : Space → Space} {E : Plane → Space} {r t : ℝ} {x : Space}

def blend (Φ χ : Space ≃ₜ Space) (p : ℝ × Space) := Φ p.2 + p.1 • (χ p.2 - Φ p.2)

theorem smooth (w : Chart W V Φ) (z : Chart W X χ) : ContDiff ℝ 2 (blend Φ χ) :=
  (w.smooth.comp contDiff_snd).add (contDiff_fst.smul
    ((z.smooth.comp contDiff_snd).sub (w.smooth.comp contDiff_snd)))

@[simp] theorem start (Φ χ : Space ≃ₜ Space) (x : Space) : blend Φ χ (0,x) = Φ x := by
  simp [blend]

@[simp] theorem finish (Φ χ : Space ≃ₜ Space) (x : Space) : blend Φ χ (1,x) = χ x := by
  simp [blend]

theorem fixed (a : Φ x = χ x) (s : ℝ) : blend Φ χ (s,x) = Φ x := by
  simp [blend,a]

theorem small (v : ContDiff ℝ 2 V) (p : Size V (1/4)) (x y : Space) :
    ‖V x - V y‖ ≤ 1/4*‖x-y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ => v.differentiable (by norm_num) _) (fun k _ => (p k).2)
      (mem_univ y) (mem_univ x)

theorem injective (w : Chart W V Φ) (z : Chart W X χ)
    (v : ContDiff ℝ 2 V) (a : Size V (1/4)) (u : ContDiff ℝ 2 X) (b : Size X (1/4))
    (ht : t ∈ Icc (0:ℝ) 1) : Function.Injective (fun x => blend Φ χ (t,x)) := by
  intro x y h
  have e (s : Space) : blend Φ χ (t,s) = s + V s + t • (X s - V s) := by
    rw [blend,w.chart,z.chart,add_sub_add_left_eq_sub]
  dsimp only at h
  rw [e,e] at h
  have g : x-y = (V y-V x)+t • ((X y-X x)-(V y-V x)) := by
    have k : x = y + V y + t • (X y-V y) - t • (X x-V x) - V x := by rw [← h]; abel
    conv_lhs => rw [k]
    simp only [smul_sub]
    abel
  have i := norm_add_le (V y-V x) (t • ((X y-X x)-(V y-V x)))
  rw [← g,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at i
  have g₁ := small v a y x
  have g₂ := small u b y x
  rw [norm_sub_rev y x] at g₁ g₂
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  linarith only [i,g₁,g₂,(mul_le_of_le_one_left (norm_nonneg _) ht.2).trans
    (norm_sub_le (X y-X x) (V y-V x))]

end Relative
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
