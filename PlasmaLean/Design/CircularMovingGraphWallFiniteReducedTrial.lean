/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReducedSmall

/-! # A fourth-moment graph chart for all ideal trials -/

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

namespace Reduced

open Material WallVacuum FiniteLift

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {T S Φ : Space ≃ₜ Space}


def distance (f g : Label) := size 4 f + size 4 g

/-- The graph chart can be made as small as needed in the uniform norm,
while keeping the estimates that absorb all nonlinear remainders. -/
theorem trial_charts (u : WallData v H μ p q b i o U J D W Ψ C)
    (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) {ε : ℝ} (pe : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ f g : Label, FiniteLift.Regular f → FiniteLift.Regular g →
      distance f g ≤ δ → ∃ V Φ, Motion i o Ψ W f g V Φ ∧ Size V 1 ∧ Size V ε ∧
        TrialBound v H V μ p q W f g i o C := by
  obtain ⟨L,c,k⟩ := ((compatible u).and (eventually_ge_atTop (1/ε))).exists
  obtain ⟨δ,p,t⟩ := small_lift u c
  refine ⟨δ,p,?_⟩
  intro f g cf cg small
  obtain ⟨V,Φ,w,h,sz,b,tiny,pay⟩ := t f g cf cg small
  have lb : 1 ≤ L*ε := (div_le_iff₀ pe).mp k
  have l : h ≤ ε := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(2+L) by have := c.1; positivity)
    linarith only [tiny,lb,pe]
  have bound (r : ℝ) (m : h ≤ r) : Size V r :=
    fun x => ⟨(sz x).1.trans m,(sz x).2.trans m⟩
  refine ⟨V,Φ,w,bound 1 b,bound ε l,?_⟩
  intro γ pg r
  obtain ⟨n,_,half⟩ := r.estimate u w.wall
  refine ⟨n,r.internal_nonneg pg pm pp pq w.map.pos,half,?_⟩
  have row := add_nonneg (weightedRow_nonneg i f) (weightedRow_nonneg o g)
  linarith only [combined u w.wall w.smooth sz w.map.pos r pg c b tiny,pay _ n half,row]

end Reduced
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
