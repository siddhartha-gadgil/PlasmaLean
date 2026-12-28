/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyWindow
public import PlasmaLean.Design.CircularMovingGraphRelRetardedBalance
public import PlasmaLean.Design.CircularMovingGraphRelRetardedSphereSymbol

/-! # The weak Maxwell light probes for signed phase differences -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

/-- The signed light-cone probe, before integration by parts. The
spatial region contains the backwards rays from the support of K. -/
def flux (t L : ℝ) (D : Set Space) (F : Fin 6 → XP → ℝ) (c : Retarded.Profile)
    (b : Symbol) (K : Space → ℝ) :=
  ∫ w : Ray, ∑ i, ∫ y, F i y * test (light K t w c b) i y
    ∂sectionMeasure t D (closedBall 0 L) ∂sphereLaw

/-- A component of the Maxwell field difference on the test ball around a. -/
def Probe (t L : ℝ) (a : Space) (R : ℝ) (D : Set Space)
    (F : Fin 6 → XP → ℝ) (c : Retarded.Profile) (b : Symbol) (u : Space → ℝ) : Prop :=
  ∀ K : Space → ℝ, ContDiff ℝ ∞ K → HasCompactSupport K →
    tsupport K ⊆ ball a R → (∀ x, 0 ≤ K x) →
    (∫ x, K x * u x) = 1 / (4 * π) * flux t L D F c b K

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
