/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteHeights

/-! # Strict energy barriers in a bounded class of regular shapes -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {γ h L : ℝ}

open FiniteLift

theorem smooth_label {f : Label} (c : ContDiff ℝ ∞ f) (t : Periodic f) : SmoothLabel f :=
  ⟨regular_of_smooth c t,loadCoeff_summable 13 c t⟩

def radius (f g : Label) := size 7 f + size 7 g

/-- On the boundary of a neighborhood in Fourier order seven, a
preassigned bound in order thirteen gives a positive uniform lower
bound on the squared reference heights. -/
theorem surface_barrier (i o : CurvedFace) {ε : ℝ} (p : 0 < ε) (R : ℝ) :
    ∃ m > (0:ℝ), ∀ {f g}, SmoothLabel f → SmoothLabel g →
      size 13 f + size 13 g ≤ R → ε ≤ radius f g →
      m ≤ (weightedRow i f f + weightedRow o g g)/2 := by
  obtain ⟨L,l,t⟩ := fifth i
  obtain ⟨M,k,u⟩ := fifth o
  have pe : 0 < (ε/2)^5 := by positivity
  let A := (L+M) * |R|^3
  have a : 0 ≤ A := by unfold A; positivity
  obtain ⟨m,j,b⟩ := exists_pos_mul_lt pe (2*A)
  refine ⟨m,j,?_⟩
  intro f g s h r w
  have first := size_nonneg 13 f
  have last := size_nonneg 13 g
  have y : (ε/2)^5 ≤ A * (weightedRow i f f + weightedRow o g g) := by
    have d := weightedRow_nonneg i f
    have e := weightedRow_nonneg o g
    unfold radius at w
    unfold A
    rcases le_total (ε/2) (size 7 f) with v|v
    · refine (pow_le_pow_left₀ (by positivity) v 5).trans ((t f s).trans ?_)
      exact mul_le_mul (mul_le_mul (le_add_of_nonneg_right k)
        (pow_le_pow_left₀ first ((le_add_of_nonneg_right last).trans (r.trans (le_abs_self R))) 3)
        (by positivity) (add_nonneg l k)) (le_add_of_nonneg_right e) d a
    refine (pow_le_pow_left₀ (by positivity : 0 ≤ ε/2) (show ε/2 ≤ size 7 g by linarith)
      5).trans ((u g h).trans ?_)
    exact mul_le_mul (mul_le_mul (le_add_of_nonneg_left l)
      (pow_le_pow_left₀ last ((le_add_of_nonneg_left first).trans (r.trans (le_abs_self R))) 3)
      (by positivity) (add_nonneg l k)) (le_add_of_nonneg_left d) e a
  by_contra! ne
  linarith only [b,y,mul_le_mul_of_nonneg_left ne.le a]

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
