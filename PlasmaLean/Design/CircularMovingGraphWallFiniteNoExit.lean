/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteExit

/-! # A fixed selection of coordinates and the no-exit theorem -/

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

/-- The chart for each admissible shape can be fixed before specifying
the energy threshold, motion, observation time or trial fields. No
continuity of the choice of charts is needed. -/
theorem Coercive.no_exit (s : Coercive v H μ p q i o Ψ W C) :
    ∃ δ > (0:ℝ), ∃ V : Label → Label → Space → Space, ∃ Φ : Label → Label → Space ≃ₜ Space,
      (∀ f g, FiniteLift.Regular f → FiniteLift.Regular g → radius f g ≤ δ →
        Motion i o Ψ W f g (V f g) (Φ f g) ∧ Size (V f g) 1) ∧
      ∀ ε ∈ Ioc (0:ℝ) δ, ∀ R : ℝ, ∃ e > (0:ℝ),
      ∀ {T : ℝ} (a b : ℝ → Label),
        ContinuousOn (fun t => radius (a t) (b t)) (Icc 0 T) →
        radius (a 0) (b 0) < ε →
        (∀ t ∈ Icc (0:ℝ) T, radius (a t) (b t) = ε →
          SmoothLabel (a t) ∧ SmoothLabel (b t) ∧ size 13 (a t) + size 13 (b t) ≤ R ∧
          ∃ γ > (1:ℝ), ∃ r : Trial v W γ, r.changeEnergy H (V (a t) (b t)) μ p q < e) →
        ∀ t ∈ Icc (0:ℝ) T, radius (a t) (b t) < ε := by
  classical
  obtain ⟨δ,d,w⟩ := s
  choose! V Φ m using w
  refine ⟨δ,d,V,Φ,fun f g a b h => ⟨(m f g a b h).1,(m f g a b h).2.1⟩,?_⟩
  intro ε pe R
  obtain ⟨e,j,k⟩ := surface_barrier i o pe.1 R
  refine ⟨e,j,?_⟩
  intro T a b con small bounds t ht
  by_contra! big
  have sub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc_right ht.2
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc ht.1 (con.mono sub)
    (show ε ∈ Icc (radius (a 0) (b 0)) (radius (a t) (b t)) from ⟨small.le,big⟩)
  change radius (a x) (b x) = ε at h
  obtain ⟨cf,cg,fine,γ,pg,r,low⟩ := bounds x (sub hx) h
  have y := k cf cg fine h.ge
  obtain ⟨n,l,_,est⟩ :=
    (m _ _ cf.toRegular cg.toRegular (h.le.trans pe.2)).2.2 γ pg r
  linarith only [n,l,est,y,low]

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
