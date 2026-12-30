/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOccupationContact
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticDrift

/-! # Unnormalized angular and field costs for general kinetic systems -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure

namespace Occupation.Variable
open Gross.Tree.Kinetic Orbit
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {ℓ a b₀ b₁ b₂ b₃ : ℝ}
    {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {P : Measure Book}
    {E : Set Book} {s : Gross.Tree.Kinetic.State}

def weighted (y : SI.System W) (i : Fin 4) (n : ℕ) (s : Gross.Tree.Kinetic.State) :=
  if n = 0 then 1 else frequency y i s * ‖s.2.2‖^n

def keep (A : Set Space) (g : Gross.Tree.Kinetic.State → ℝ) (s : Gross.Tree.Kinetic.State) :=
  if s.2.1 ∈ A then g s else 0

/-- The zeroth moment is the occupation mass. Higher orders are
weighted by the actual collision frequency. These are totals. -/
def total (D : Set Space) (y : SI.System W) (A : Set Space) (i : Fin 4) (n : ℕ) :=
  ∫ s, keep A (weighted y i n) s ∂occupied D y i 0 10

def exposure (B : Space → Space) (ℓ : ℝ) (D : Set Space)
    (y : SI.System W) (A : Set Space) (i : Fin 4) :=
  ∫ s, keep A (fun z => ‖Magnetic.mismatch B ℓ y i z‖) s ∂occupied D y i 0 10

def charge (B : Space → Space) (ℓ : ℝ) (y : SI.System W) (A : Set Space)
    (i : Fin 4) (b₀ b₁ b₂ b₃ : ℝ) (s : Gross.Tree.Kinetic.State) :=
  if s.2.1 ∈ A then b₀ + b₁ * (frequency y i s * ‖s.2.2‖) +
    b₂ * (frequency y i s * ‖s.2.2‖^2) + b₃ * ‖Magnetic.mismatch B ℓ y i s‖ else 0

theorem charge_eq (B : Space → Space) (ℓ : ℝ) (y : SI.System W) (A : Set Space)
    (i : Fin 4) (b₀ b₁ b₂ b₃ : ℝ) :
    charge B ℓ y A i b₀ b₁ b₂ b₃ = (fun s =>
      b₀ * keep A (weighted y i 0) s + b₁ * keep A (weighted y i 1) s +
      b₂ * keep A (weighted y i 2) s +
      b₃ * keep A (fun z => ‖Magnetic.mismatch B ℓ y i z‖) s) := by
  funext s
  by_cases j : s.2.1 ∈ A <;> simp [charge,keep,weighted,j]

theorem keep_int (m : MeasurableSet A) {g : Gross.Tree.Kinetic.State → ℝ}
    (k : Integrable g (occupied D y i 0 10)) :
    Integrable (keep A g) (occupied D y i 0 10) :=
  k.indicator (m.preimage measurable_snd.fst)

end Occupation.Variable

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
