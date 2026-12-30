/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFiniteFreeRest

/-! # The full common-lift theorem for the prescribed collar minimum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

namespace WallPath.Nonlinear.Audit
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ Φ χ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
    {P B V X Y Z : Space → Space} {f g : Label}

open Reduced

/-- The minimum measured with one fixed collar pair also applies to
data given through every common lift of the same two normal graphs.
Here the only smallness assumption is on the heights. -/
def LiftFree (v : TraceVacuum l j A M G F) (H : Space → Space) (μ p q : ℝ)
    (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (W : Set Space) (C : ℝ)
    (t : Collars Ψ i o W) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ f g : Label, FiniteLift.Regular f → FiniteLift.Regular g →
    distance f g ≤ δ →
    let V := t.lift (f,g)
    ∃ Φ, Motion i o Ψ W f g V Φ ∧ Size V ε ∧
      TrialBound v H V μ p q W f g i o C ∧
      Sharp v H V μ p q W f g i o C Φ ∧
      ∀ X χ, Motion i o Ψ W f g X χ →
        ∀ γ > (1:ℝ), ∀ r : Trial v W γ,
        (∃ s : Trial v W γ, SameTrial H μ p q X V χ Φ r s) ∧
        0 ≤ r.changeEnergy H X μ p q ∧
        (r.changeEnergy H X μ p q = 0 → AtRest H r f g χ)

/-- The same δ works in both statements. The arbitrary lift is
quantified after δ and may have arbitrarily large derivatives. -/
theorem lift_free (u : WallData v H μ p q b i o U J D W Ψ C)
    (globalB : GlobalMagnetic (v.field H))
    (pm : 0 < μ) (pq : q < p) (qq : 0 < q) (t : Collars Ψ i o W) :
    LiftFree v H μ p q i o Ψ W C t := by
  intro ε pe
  obtain ⟨δ,pd,h⟩ := prescribed u pm pq qq t ε pe
  refine ⟨δ,pd,fun f g hf hg hs => ?_⟩
  obtain ⟨Φ,w,_,sv,_,hb,sharp',eq⟩ := h f g hf hg hs
  refine ⟨Φ,w,sv,hb,sharp',?_⟩
  intro X χ z γ pg r
  obtain ⟨s,same⟩ := free_transfer u z w globalB r
  refine ⟨⟨s,same⟩,?_,fun e => same.rest ((eq γ pg s).mp (same.energy.symm.trans e))⟩
  obtain ⟨m,j,_,d⟩ := hb γ pg s
  have a := add_nonneg (weightedRow_nonneg i f) (weightedRow_nonneg o g)
  rw [same.energy]
  linarith only [m,j,a,d]

end WallPath.Nonlinear.Audit

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
