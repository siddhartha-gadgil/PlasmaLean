/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEndpointSmall

/-! # The physical minimum for maps specified directly between moving cells -/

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

/-- The two material maps can be specified directly. Only
their images, positions, smoothness and orientation are constrained.
Their boundary parametrizations need not agree with the chart or with
one another. The chart itself realizes at least one such pair. -/
theorem direct_physical_minimum (u : WallData v H μ p q b i o U J D W Ψ C)
    (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    ∃ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ f g : Label, FiniteLift.Regular f → FiniteLift.Regular g →
      radius f g ≤ δ → ∃ V Φ, Motion i o Ψ W f g V Φ ∧ Size V 1 ∧ Size V ε ∧
      ∃ y : Space → Space, Allowed (W \ core v.S v.w) Φ (H+v.correction.Y) y ∧
      HarmonicField (W \ Φ '' core v.S v.w) y ∧
      ∀ γ > (1:ℝ), ∀ {P Q : Space ≃ₜ Space},
      Deforms (core v.R v.z) (Φ '' core v.R v.z) ε P →
      Deforms (core v.S v.w \ core v.R v.z) ((Φ '' core v.S v.w) \ (Φ '' core v.R v.z)) ε Q →
      ∀ Y, Allowed (W \ core v.S v.w) Φ (H+v.correction.Y) Y →
      let E := potential v W μ p q γ Φ P Q Y - base v H W μ p q γ
      let loss := Load.energy (W \ Φ '' core v.S v.w) (Y-y)
      shape i o f g C + loss ≤ E ∧
      μ * min p q * materialDensityError v P Q ^ 2 ≤
        2 * volume.real W * (E - shape i o f g C - loss) := by
  obtain ⟨η,pη,c⟩ := Endpoint.radius u
  obtain ⟨δ,e,w⟩ := material_charts u pm pp pq (half_pos pη)
  refine ⟨η/2,half_pos pη,δ,e,?_⟩
  intro f g cf cg r
  obtain ⟨V,Φ,k,h,m,j⟩ := w f g cf cg r
  obtain ⟨y,y₀,y₁,y₂⟩ := harmonic_gap u k.map
  rw [gap_image k.map] at y₁
  refine ⟨V,Φ,k,h,m,y,y₀,y₁,?_⟩
  intro γ pg P Q a d Y fy E loss
  obtain ⟨t,eq,dens⟩ := material_trial u c k m a d y₀ pg pm pp pq
  have split : E = t.changeEnergy H V μ p q + loss := by
    rw [eq]
    unfold E loss potential
    rw [y₂ Y fy]
    ring
  obtain ⟨_,n,k',l⟩ := j γ pg t
  have s : (i.loadHalf f + o.loadHalf g)/C ≤ t.field H V :=
    (div_le_iff₀ u.pos).mpr (by rw [mul_comm]; exact k')
  have budget : t.internal V μ p q ≤ E - shape i o f g C - loss := by
    unfold shape
    linarith only [s,l,split]
  exact ⟨by linarith only [budget,n],dens.trans
    (mul_le_mul_of_nonneg_left budget (by positivity))⟩

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
