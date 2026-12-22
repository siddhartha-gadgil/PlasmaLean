/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallGraphEnergy

/-! # Extension of a local normal graph by a smooth change of time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

theorem height_extend {δ : ℝ} (pd : 0 < δ) {f : Plane × ℝ → ℝ}
    (cf : ContDiffOn ℝ 1 f {p | |p.2| < δ}) (zero : ∀ q, f (q,0) = 0) :
    ∃ h : Plane → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry h) ∧ (∀ q, h q 0 = 0) ∧
      ∀ s : ℝ, |s| ≤ δ/2 → ∀ q, h q s = f (q,s) := by
  let χ : ContDiffBump (0:ℝ) := ⟨δ/2, δ, half_pos pd, half_lt_self pd⟩
  let τ := fun s : ℝ => χ s * s
  have ct : ContDiff ℝ 1 τ := χ.contDiff.mul contDiff_id
  have small (s : ℝ) : |τ s| < δ := by
    by_cases sm : |s| < δ
    · rw [show τ s = χ s * s from rfl,abs_mul,abs_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg s) χ.le_one).trans_lt sm
    · have e : χ s = 0 := χ.zero_of_le_dist (by simpa [χ,Real.dist_eq] using le_of_not_gt sm)
      simpa [τ,e] using pd
  refine ⟨fun q s => f (q,τ s),?_,fun q => by simp [τ,zero],?_⟩
  · exact cf.comp_contDiff (contDiff_fst.prodMk (ct.comp contDiff_snd)) (fun p => small p.2)
  · intro s hs q
    have e : χ s = 1 := χ.one_of_mem_closedBall (by simpa [χ,Real.dist_eq] using hs)
    simp [τ,e]

end Persist

end PlasmaLean.Circular.Construction.Flow
