/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEndpointActual

/-! # A finite-time energy test stated on the actual material maps -/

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

/-- A crossing can be ruled out using a budget for the actual material
maps and fields. The hypotheses at the crossing do not refer to a slip
factorization, an isotopy, or any bound on derivative size. -/
theorem direct_physical_no_exit (u : WallData v H μ p q b i o U J D W Ψ C)
    (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    ∃ τ > (0:ℝ), ∃ δ > (0:ℝ), ∃ V : Label → Label → Space → Space,
      ∃ Φ : Label → Label → Space ≃ₜ Space,
      (∀ f g, FiniteLift.Regular f → FiniteLift.Regular g → radius f g ≤ δ →
        Motion i o Ψ W f g (V f g) (Φ f g) ∧ Size (V f g) 1 ∧ Size (V f g) τ) ∧
      ∀ ε ∈ Ioc (0:ℝ) δ, ∀ R : ℝ, ∃ e > (0:ℝ),
      ∀ {t₁ : ℝ} (a b : ℝ → Label) (γ E work : ℝ), 1 < γ →
        E + work < base v H W μ p q γ + e →
        ContinuousOn (fun t => radius (a t) (b t)) (Icc 0 t₁) →
        radius (a 0) (b 0) < ε →
        (∀ t ∈ Icc (0:ℝ) t₁, radius (a t) (b t) = ε →
          SmoothLabel (a t) ∧ SmoothLabel (b t) ∧ size 13 (a t) + size 13 (b t) ≤ R ∧
          let F := Φ (a t) (b t)
          ∃ P Q Y, Deforms (core v.R v.z) (F '' core v.R v.z) τ P ∧
            Deforms (core v.S v.w \ core v.R v.z)
              ((F '' core v.S v.w) \ (F '' core v.R v.z)) τ Q ∧
            Allowed (W \ core v.S v.w) F (H+v.correction.Y) Y ∧
            ∃ k ≥ (0:ℝ), potential v W μ p q γ F P Q Y + k ≤ E + work) →
        ∀ t ∈ Icc (0:ℝ) t₁, radius (a t) (b t) < ε := by
  classical
  obtain ⟨η,pη,c⟩ := Endpoint.radius u
  obtain ⟨δ,l,w⟩ := material_charts u pm pp pq (half_pos pη)
  choose! V Φ m using w
  refine ⟨η/2,half_pos pη,δ,l,V,Φ,fun f g h k t =>
    ⟨(m f g h k t).1,(m f g h k t).2.1,(m f g h k t).2.2.1⟩,?_⟩
  intro ε pe R
  obtain ⟨e,j,barrier⟩ := surface_barrier i o pe.1 R
  refine ⟨e,j,?_⟩
  intro t₁ a b γ E work pg small con start data t ht
  by_contra! big
  have sub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) t₁ := Icc_subset_Icc_right ht.2
  obtain ⟨x,hx,hit⟩ := intermediate_value_Icc ht.1 (con.mono sub)
    (show ε ∈ Icc (radius (a 0) (b 0)) (radius (a t) (b t)) from ⟨start.le,big⟩)
  change radius (a x) (b x) = ε at hit
  obtain ⟨cf,cg,k,P,Q,Y,h,d,y,cost,pay,budget⟩ := data x (sub hx) hit
  have gap := barrier cf cg k hit.ge
  obtain ⟨w,_,sz,bd⟩ := m _ _ cf.toRegular cg.toRegular (hit.le.trans pe.2)
  obtain ⟨r,eq,_⟩ := material_trial u c w sz h d y pg pm pp pq
  obtain ⟨n,z,_,est⟩ := bd γ pg r
  linarith only [n,z,est,gap,eq,pay,budget,small]

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
