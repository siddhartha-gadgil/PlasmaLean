/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteBarrier

/-! # Conditional nonlinear stability of the two pressure interfaces -/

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

/-- Any displaced pressure surface strictly increases the potential
energy in its common chart, even after minimization over flux changes
and mass rearrangements. There is no equality claim about labels of
individual particles within a fixed interface. -/
theorem Coercive.strict (s : Coercive v H μ p q i o Ψ W C) :
    ∃ δ > (0:ℝ), ∀ f g : Label, FiniteLift.Regular f → FiniteLift.Regular g →
      radius f g ≤ δ → (f ≠ 0 ∨ g ≠ 0) →
      ∃ V Φ, Motion i o Ψ W f g V Φ ∧ Size V 1 ∧
        ∃ m > (0:ℝ), ∀ γ > (1:ℝ), ∀ r : Trial v W γ, m ≤ r.changeEnergy H V μ p q := by
  obtain ⟨δ,b,t⟩ := s
  refine ⟨δ,b,?_⟩
  intro f g cf cg a n
  obtain ⟨V,Φ,w,sz,c⟩ := t f g cf cg a
  have x := weightedRow_nonneg i f
  have y := weightedRow_nonneg o g
  have pos : 0 < weightedRow i f f + weightedRow o g g := by
    by_contra! h
    have e := weightedRow_definite i cf.continuous cf.periodic (by linarith)
    have d := weightedRow_definite o cg.continuous cg.periodic (by linarith)
    exact n.elim (· e) (· d)
  refine ⟨V,Φ,w,sz,_,half_pos pos,?_⟩
  intro γ pg r
  obtain ⟨l,k,_,low⟩ := c γ pg r
  linarith only [l,k,low]


/-- At any attempted exit while the order-13 norm is bounded, the energy
must cross a positive threshold. No differential equation is assumed. -/
theorem Coercive.exit_price (s : Coercive v H μ p q i o Ψ W C) :
    ∃ δ > (0:ℝ), ∀ ε ∈ Ioc (0:ℝ) δ, ∀ R : ℝ, ∃ e > (0:ℝ),
      ∀ {T : ℝ} (a b : ℝ → Label), 0 ≤ T →
        ContinuousOn (fun t => radius (a t) (b t)) (Icc 0 T) →
        radius (a 0) (b 0) < ε → ε ≤ radius (a T) (b T) →
        (∀ t ∈ Icc (0:ℝ) T, SmoothLabel (a t) ∧ SmoothLabel (b t) ∧
          size 13 (a t) + size 13 (b t) ≤ R) →
        ∃ t ∈ Icc (0:ℝ) T, radius (a t) (b t) = ε ∧
        ∃ V Φ, Motion i o Ψ W (a t) (b t) V Φ ∧ Size V 1 ∧
          ∀ γ > (1:ℝ), ∀ r : Trial v W γ, e ≤ r.changeEnergy H V μ p q := by
  obtain ⟨δ,p,t⟩ := s
  refine ⟨δ,p,?_⟩
  intro ε pe R
  obtain ⟨e,j,q⟩ := surface_barrier i o pe.1 R
  refine ⟨e,j,?_⟩
  intro T a b pt con ha hb bounds
  obtain ⟨x,hx,w⟩ := intermediate_value_Icc pt con
    (show ε ∈ Icc (radius (a 0) (b 0)) (radius (a T) (b T)) from ⟨ha.le,hb⟩)
  change radius (a x) (b x) = ε at w
  obtain ⟨cf,cg,m⟩ := bounds x hx
  have y := q cf cg m w.ge
  obtain ⟨V,Φ,u,z,k⟩ := t _ _ cf.toRegular cg.toRegular (w.le.trans pe.2)
  refine ⟨x,hx,w,V,Φ,u,z,?_⟩
  intro γ pg r
  obtain ⟨n,h,_,est⟩ := k γ pg r
  linarith only [n,h,est,y]

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
