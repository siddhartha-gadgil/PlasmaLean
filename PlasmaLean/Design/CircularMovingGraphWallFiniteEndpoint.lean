/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEndpointMinimum

/-! # Finite-time energy confinement with endpoint certificates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {T S Φ : Space ≃ₜ Space}


open FiniteLift

/-- Conditional no-exit estimate. At a hypothetical crossing it suffices
to describe each material rearrangement by a smooth endpoint with the
stated position bound or by an isotopy. The energy budget includes any
nonnegative kinetic energy. This does not assert dynamical existence. -/
theorem endpoint_physical_no_exit (u : WallData v H μ p q b i o U J D W Ψ C)
    (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    ∃ η > (0:ℝ), ∃ δ > (0:ℝ), ∃ V : Label → Label → Space → Space, ∃ Φ : Label → Label → Space ≃ₜ Space,
      (∀ f g, FiniteLift.Regular f → FiniteLift.Regular g → radius f g ≤ δ →
        Motion i o Ψ W f g (V f g) (Φ f g) ∧ Size (V f g) 1) ∧
      ∀ ε ∈ Ioc (0:ℝ) δ, ∀ R : ℝ, ∃ e > (0:ℝ),
      ∀ {t₁ : ℝ} (a b : ℝ → Label) (γ E work : ℝ), 1 < γ →
        E + work < base v H W μ p q γ + e →
        ContinuousOn (fun t => radius (a t) (b t)) (Icc 0 t₁) →
        radius (a 0) (b 0) < ε →
        (∀ t ∈ Icc (0:ℝ) t₁, radius (a t) (b t) = ε →
          SmoothLabel (a t) ∧ SmoothLabel (b t) ∧ size 13 (a t) + size 13 (b t) ≤ R ∧
          let P := Φ (a t) (b t)
          ∃ T S Y, (MaterialPath (core v.R v.z) T ∨ Slip (core v.R v.z) η T) ∧
            (MaterialPath (core v.S v.w \ core v.R v.z) S ∨
              Slip (core v.S v.w \ core v.R v.z) η S) ∧
            Allowed (W \ core v.S v.w) P (H+v.correction.Y) Y ∧
            ∃ k ≥ (0:ℝ), potential v W μ p q γ P (T.trans P) (S.trans P) Y + k ≤ E + work) →
        ∀ t ∈ Icc (0:ℝ) t₁, radius (a t) (b t) < ε := by
  obtain ⟨η,pη,jr⟩ := Endpoint.radius u
  obtain ⟨δ,l,V,Φ,c,s⟩ := (coercive u pm pp pq).no_exit
  refine ⟨η,pη,δ,l,V,Φ,c,?_⟩
  intro ε pe R
  obtain ⟨e,j,t⟩ := s ε pe R
  refine ⟨e,j,?_⟩
  intro t₁ a b γ E work pg small con h data
  apply t a b con h
  intro x hx reach
  obtain ⟨cf,cg,k,T,S,Y,m,n,y,cost,pay,budget⟩ := data x hx reach
  have w := (c _ _ cf.toRegular cg.toRegular (reach.le.trans pe.2)).1
  obtain ⟨Z,z,eq⟩ := endpoint_realized u jr w m n y
  refine ⟨cf,cg,k,γ,pg,Trial.endpoint u jr m n z γ,?_⟩
  rw [eq γ]
  linarith only [pay,budget,small]

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
