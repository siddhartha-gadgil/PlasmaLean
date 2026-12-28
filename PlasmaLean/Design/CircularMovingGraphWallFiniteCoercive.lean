/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteLifts

/-! # Nonlinear coercivity for the two-interface fixed-wall equilibrium -/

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

/-- Exact energy in a normal graph chart. This estimate has one
neighborhood for both moving pressure interfaces, for all adiabatic
exponents greater than one and all permitted fluxes and masses. -/
def Coercive (v : TraceVacuum l j A M G F) (H : Space → Space) (μ p q : ℝ)
    (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (W : Set Space) (C : ℝ) : Prop :=
  ∃ δ > (0:ℝ), ∀ f g : Label, FiniteLift.Regular f → FiniteLift.Regular g →
    size 7 f + size 7 g ≤ δ →
    ∃ V Φ, Motion i o Ψ W f g V Φ ∧
    Size V 1 ∧
    ∀ γ > (1:ℝ), ∀ r : Trial v W γ,
      0 ≤ r.field H V ∧ 0 ≤ r.internal V μ p q ∧
      i.loadHalf f + o.loadHalf g ≤ C * r.field H V ∧
      r.field H V / 4 + (weightedRow i f f + weightedRow o g g)/2 +
        r.internal V μ p q ≤ r.changeEnergy H V μ p q

include u

/-- Local finite-displacement minimum of the potential energy.
The result does not require a differentiable family of minimizers or
the existence of an ideal time evolution. -/
theorem coercive (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    Coercive v H μ p q i o Ψ W C := by
  obtain ⟨L,c⟩ := (compatible u).exists
  obtain ⟨δ,p,t⟩ := lifts u c
  refine ⟨δ,p,?_⟩
  intro f g cf cg small
  obtain ⟨V,Φ,w,h,sz,b,tiny,pay⟩ := t f g cf cg small
  refine ⟨V,Φ,w,fun x => ⟨(sz x).1.trans b,(sz x).2.trans b⟩,?_⟩
  intro γ pg r
  obtain ⟨n,_,half⟩ := r.estimate u w.wall
  refine ⟨n,r.internal_nonneg pg pm pp pq w.map.pos,half,?_⟩
  linarith only [summed u w.wall w.smooth sz w.map.pos r pg c b tiny,pay]

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
