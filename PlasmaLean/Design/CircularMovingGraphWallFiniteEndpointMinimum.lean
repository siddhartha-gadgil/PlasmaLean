/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEndpointRealized

/-! # Physical minimum for independent finite material endpoints -/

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

/-- The fixed-cell slip tolerance and graph radius are chosen first.
Within each cell a smooth endpoint close in position suffices, with no
isotopy hypothesis and no derivative smallness. An arbitrary material
isotopy is also allowed, independently on either side. -/
theorem endpoint_physical_minimum (u : WallData v H μ p q b i o U J D W Ψ C)
    (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    ∃ η > (0:ℝ), ∃ δ > (0:ℝ), ∀ f g : Label, FiniteLift.Regular f → FiniteLift.Regular g →
      radius f g ≤ δ → ∃ V Φ, Motion i o Ψ W f g V Φ ∧ Size V 1 ∧
      ∃ y : Space → Space, Allowed (W \ core v.S v.w) Φ (H+v.correction.Y) y ∧
      HarmonicField (W \ Φ '' core v.S v.w) y ∧
      ∀ γ > (1:ℝ), ∀ {T S : Space ≃ₜ Space}, (MaterialPath (core v.R v.z) T ∨
        Slip (core v.R v.z) η T) →
      (MaterialPath (core v.S v.w \ core v.R v.z) S ∨
        Slip (core v.S v.w \ core v.R v.z) η S) →
      ∀ Y, Allowed (W \ core v.S v.w) Φ (H+v.correction.Y) Y →
      let E := potential v W μ p q γ Φ (T.trans Φ) (S.trans Φ) Y - base v H W μ p q γ
      let loss := Load.energy (W \ Φ '' core v.S v.w) (Y-y)
      shape i o f g C + loss ≤ E ∧
      μ * min p q * densityError v T S Φ ^ 2 ≤
        2 * volume.real W * (E - shape i o f g C - loss) := by
  obtain ⟨η,pη,c⟩ := Endpoint.radius u
  obtain ⟨δ,e,w⟩ := coercive u pm pp pq
  refine ⟨η,pη,δ,e,?_⟩
  intro f g cf cg r
  obtain ⟨V,Φ,k,h,j⟩ := w f g cf cg r
  obtain ⟨y,y₀,y₁,y₂⟩ := harmonic_gap u k.map
  rw [gap_image k.map] at y₁
  refine ⟨V,Φ,k,h,y,y₀,y₁,?_⟩
  intro γ pg T S a d Y m E loss
  have z := y₂ Y m
  have split : E = potential v W μ p q γ Φ (T.trans Φ) (S.trans Φ) y -
      base v H W μ p q γ + loss := by
    unfold E loss potential
    rw [z]
    ring
  obtain ⟨x,q⟩ := endpoint_physical_bound u c k j pm pp pq a d y₀ pg
  rw [split,add_sub_right_comm,add_sub_cancel_right]
  exact ⟨add_le_add_left x loss,q⟩

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
