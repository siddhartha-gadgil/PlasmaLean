/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLoadPhysical

/-! # Vanishing tests and exterior normal loads on displaced interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.Load
open CoilControl
open scoped RealInnerProductSpace
variable {K M A : Map3}

/-- A test vanishing on the face has zero derivative in every tangent direction. -/
theorem zero_trace (ck : ContDiff ℝ 1 K) (tan : ∀ q, ∃ v, fderiv ℝ K q v = A q)
    {u : Space → ℝ} (cu : ContDiff ℝ 2 u) (z : ∀ q, u (K q) = 0) (h : Label) :
    SmoothBoundary.cell (fun q => h q * fderiv ℝ u (K q) (faceJac K q • A q)) = 0 := by
  have e : u ∘ K = fun _ => (0 : ℝ) := funext z
  have a (q) : fderiv ℝ u (K q) (faceJac K q • A q) = 0 := by
    obtain ⟨v,hv⟩ := tan q
    rw [← hv,← map_smul,← ContinuousLinearMap.comp_apply,← fderiv_comp _
      (cu.differentiable (by norm_num) _) (ck.differentiable one_ne_zero _),e]
    simp
  simp [SmoothBoundary.cell,a]

theorem exterior_side {D : Set Space} {Y : Space → Space} {h : Label}
    (mem : MemLp Y 2 (volume.restrict D))
    (test : ∀ u : Space → ℝ, ContDiff ℝ 2 u → HasCompactSupport u →
      (∫ x in D, ⟪Y x, gradient u x⟫) =
        -SmoothBoundary.cell (fun q => h q * fderiv ℝ u (K q) (faceJac K q • A q))) :
    Side K M A h D Y := by
  refine ⟨mem,?_⟩
  intro u cu ku _
  rw [test u cu ku,neg_sq]

end Persist.Load
end PlasmaLean.Circular.Construction.Flow
