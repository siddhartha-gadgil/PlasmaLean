/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditPrescribed
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressSheets
public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewAnyLift

/-! # Sheet equations and arbitrary cutoff comparisons for a fixed wall -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear.Stress
open WallClose Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

/-- Classical bulk and sheet equations for every admissible choice of
form completion, evolution and labels. -/
def SheetEquations : Prop :=
  ∀ {ρ σ γ : ℝ} (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)
    (r : Evolution u s) (k : Audit.Labels u s), 0 < ρ → 0 < σ →
    ∀ f : ℝ → s.V, ContDiff ℝ 2 (s.j ∘ f) → (∀ t, ClassicalState u s r (f t)) →
      ((∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → Tested s.j f φ) ↔
        ∀ t, ∀ a : Spatial u s r.strain k (f t),
          a.equations (-deriv (deriv (s.j ∘ f)) t))

theorem all_sheets : SheetEquations u :=
  fun s r k hr hs _ d h => sheets u s r k hr hs d h

end WallLinear.Stress

namespace WallPath.Nonlinear.Audit
open FiniteLift

/-- Arbitrary smooth prescribed cutoffs and only the fourth absolute
Fourier moment, with comparison against any common lift. -/
def AnyCutoffs (μ p q : ℝ) : WallConclusion := fun v H i o Ψ W C =>
  ∀ (a : Custom.Bands Ψ i o W) (χ ψ : ℝ → ℝ)
    (w : Custom.Window a.first.width χ) (z : Custom.Window a.second.width ψ),
    ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ f g : Label, Fourth f → Fourth g →
      size 4 f + size 4 g ≤ δ →
      let V := (a.choose χ ψ w z).lift (f,g)
      ∃ Φ, Size V ε ∧ Custom.Comparison v H μ p q i o Ψ W C f g V Φ

end WallPath.Nonlinear.Audit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
