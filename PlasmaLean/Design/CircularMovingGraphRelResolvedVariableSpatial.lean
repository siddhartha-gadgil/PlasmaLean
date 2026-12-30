/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableDetector

/-! # Contact bound for any regular pressure collar -/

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

theorem localized_spatial (reg : Cuts.Regular D) (m : MeasurableSet A) (i : Fin 4)
    (p : Gross.Tree.Kinetic.Process D y i P) (l : u ∈ Maximal.Spatial.wide y i)
    (pa : 0 < a)
    (j : ∀ᵐ z ∂P, z ∈ E →
      ∃ t ∈ Icc (z first).1 (z last).1 ∩ I, u.1 (travel z t) ≤ a)
    (b : ∀ᵐ s ∂occupied D y i 0 10,
      Maximal.collarCost y i u a s ≤ charge B ℓ y A i b₀ b₁ b₂ b₃ s)
    (k : Integrable (keep A (fun z => ‖Magnetic.mismatch B ℓ y i z‖)) (occupied D y i 0 10)) :
    P.real E ≤ (incoming D y i 0 10).real {s | u.1 s < 4*a} +
      (b₀ * total D y A i 0 + b₁ * total D y A i 1 + b₂ * total D y A i 2 +
        b₃ * exposure B ℓ D y A i) := by
  rw [charge_eq] at b
  exact (Maximal.Spatial.localized reg p l pa j).trans <| add_le_add le_rfl
    (compare reg m i (b₀:=b₀) (b₁:=b₁) (b₂:=b₂) (b₃:=b₃)
      k (Maximal.Spatial.cost_integrable reg l a) b)

end Occupation.Variable

namespace Orbit.Magnetic.Interface
open Gross.Tree.Kinetic
variable {W D A U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B}
    {ℓ r P V : ℝ} {s : Gross.Tree.Kinetic.State} {R : Measure Book}

open Occupation.Variable

/-- A direct force-error estimate applies even when the useful
momentum cap holds only inside the collar. The assumption is on
Eulerian entry and occupation measures. -/
theorem regular_local (reg : Cuts.Regular D) (s : RegularCollar k)
    (c : IsCompact (closure k.Ω)) (u : U ⊆ k.sheet)
    (g : Gross.Tree.Kinetic.Process D y i R) (l : 0 < ℓ) (p : 0 ≤ P)
    (d : 0 ≤ V) (v : Speed i P V) (n : Window k i ℓ P r)
    (q : ∀ᵐ t ∂occupied D y i 0 10, 0 ≤ frequency y i t)
    (b : ∀ᵐ t ∂incoming D y i 0 10, t ∈ zoneCap k ℓ P)
    (o : ∀ᵐ t ∂occupied D y i 0 10, t ∈ zoneCap k ℓ P) :
    R.real (reaching U ℓ) ≤ R.real (arriving (shell k ℓ r)) +
      (motionCost k ℓ D y i P V r +
       forceWeight k ℓ r * Occupation.Variable.exposure B ℓ D y (shell k ℓ r) i) := by
  obtain ⟨m⟩ := mask_exists k c
  have f : ∀ᵐ z ∂R, Cap k ℓ z P :=
    (throughout reg g (closed_zone k ℓ P) b o).mono fun _ e t j => e j
  have j := detect m n g f u
  have h := Occupation.Variable.localized_spatial reg (shell_meas k ℓ r) i g
    (Maximal.Spatial.detector_mem m ℓ i y s) (sq_pos_of_pos n.1) j
    (b₀:=baseline k ℓ i P V r) (b₁:=angular k ℓ i r) (b₂:=variance k ℓ i r)
    (b₃:=forceWeight k ℓ r) (by
      filter_upwards [q,o] with t a e
      exact moving_charge m n l p d v a e)
    (closed_mismatch reg (shell_closed k ℓ r) y i (shell_field n))
  exact h.trans (add_le_add (localized_entries m n g b) le_rfl)


end Orbit.Magnetic.Interface

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
