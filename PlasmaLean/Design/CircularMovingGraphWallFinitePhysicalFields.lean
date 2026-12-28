/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteMeasuredEndpoint

/-! # Simultaneous control of magnetic field, density and surface errors -/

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

variable {T S Φ : Space ≃ₜ Space}

open FiniteLift

/-- The reference prediction in each moved cell is B(x) + DB(x)V(x)
at y = Φ(x). Its squared L² error relative to the true transported
field is controlled by the same excess that bounds both shape and mass.
The minimizing weak vacuum is compared to its own first-order prediction.
All deviations of an arbitrary admissible vacuum from this minimizer
are charged their exact squared L² cost. -/
theorem physical_fields (u : WallData v H μ p q b i o U J D W Ψ C)
    (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    ∃ η > (0:ℝ), ∃ δ > (0:ℝ), ∀ f g : Label, FiniteLift.Regular f → FiniteLift.Regular g →
      radius f g ≤ δ → ∃ V Φ, Motion i o Ψ W f g V Φ ∧ Size V 1 ∧
      ∃ y : Space → Space, Allowed (W \ core v.S v.w) Φ (H+v.correction.Y) y ∧
      HarmonicField (W \ Φ '' core v.S v.w) y ∧
      ∀ γ > (1:ℝ), ∀ {T S : Space ≃ₜ Space}, Endpoint.Candidate (core v.R v.z) η T →
      Endpoint.Candidate (core v.S v.w \ core v.R v.z) η S →
      ∀ Y, Allowed (W \ core v.S v.w) Φ (H+v.correction.Y) Y →
      let E := potential v W μ p q γ Φ (T.trans Φ) (S.trans Φ) Y - base v H W μ p q γ
      let cost := actual v W Φ T S V H y / 128 + shape i o f g C / 2 +
        Load.energy (W \ Φ '' core v.S v.w) (Y-y)
      cost ≤ E ∧
      μ * min p q * densityError v T S Φ ^ 2 ≤ 2 * volume.real W * (E - cost) := by
  obtain ⟨η,e,r⟩ := Endpoint.radius u
  obtain ⟨L,c⟩ := (compatible u).exists
  obtain ⟨δ,k,t⟩ := lifts u c
  refine ⟨η,e,δ,k,?_⟩
  intro f g cf cg small
  obtain ⟨V,Φ,w,h,z,l,tiny,pay⟩ := t f g cf cg small
  obtain ⟨y,i,j,y₂⟩ := harmonic_gap u w.map
  rw [gap_image w.map] at j
  refine ⟨V,Φ,w,fun x => ⟨(z x).1.trans l,(z x).2.trans l⟩,y,i,j,?_⟩
  intro γ pg T S a d Y m E cost
  obtain ⟨Z,n,eq⟩ := endpoint_measured u r w a d i
  let R := Trial.endpoint u r a d n γ
  have v := R.moved_energy u w z c l tiny pay pg
  rw [(eq γ).1,(eq γ).2] at v
  have non := R.internal_nonneg pg pm pp pq w.map.pos
  have enough : R.internal V μ p q ≤ E - cost := by
    unfold E cost potential
    rw [y₂ Y m]
    unfold potential at v
    linarith only [v]
  exact ⟨by linarith only [enough,non],(Trial.endpoint_density u r a d n pg w pm pp pq).trans
    (mul_le_mul_of_nonneg_left enough (by positivity))⟩

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
