/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableShell

/-! # Lifetime first magnetic contact with the actual unsteady fields and scattering -/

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

namespace Orbit.Magnetic
open Gross.Tree.Kinetic
variable {W D A U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B}
    {ℓ r P V : ℝ} {s : Gross.Tree.Kinetic.State} {R : Measure Book}

open Occupation.Variable

def motionCost (k : Collar B) (ℓ : ℝ) (D : Set Space) (y : SI.System W)
    (i : Fin 4) (P V r : ℝ) :=
  baseline k ℓ i P V r * total D y (shell k ℓ r) i 0 +
  angular k ℓ i r * total D y (shell k ℓ r) i 1 +
  variance k ℓ i r * total D y (shell k ℓ r) i 2

def fieldCost (k : Collar B) (ℓ : ℝ) (D : Set Space) (y : SI.System W)
    (i : Fin 4) (r : ℝ) :=
  forceWeight k ℓ r * (L2 D (shell k ℓ r) (error B ℓ y (shell k ℓ r)) *
    L2 D (shell k ℓ r) (number y i))

/-- A direct force-error estimate applies even when the useful
momentum cap holds only inside the collar. The assumption is on
Eulerian entry and occupation measures. -/
theorem moving_local (reg : Cuts.Regular D) (s : Smooth k)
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
  have h := Occupation.Variable.localized reg (shell_meas k ℓ r) i g
    (detector_mem m ℓ i y s) (sq_pos_of_pos n.1) j
    (b₀:=baseline k ℓ i P V r) (b₁:=angular k ℓ i r) (b₂:=variance k ℓ i r)
    (b₃:=forceWeight k ℓ r) (by
      filter_upwards [q,o] with t a e
      exact moving_charge m n l p d v a e)
    (closed_mismatch reg (shell_closed k ℓ r) y i (shell_field n))
  exact h.trans (add_le_add (localized_entries m n g b) le_rfl)

/-- The actual field mismatch is controlled by spacetime L² norms
over the same physical shell, with no frozen-zone assumption. -/
theorem moving_contacts (reg : Cuts.Regular D) (s : Smooth k)
    (c : IsCompact (closure k.Ω)) (u : U ⊆ k.sheet)
    (g : Gross.Tree.Kinetic.Process D y i R) (l : 0 < ℓ) (p : (y.u i).R ≤ P)
    (d : 0 ≤ V) (v : Speed i P V) (n : Window k i ℓ P r)
    (q : ∀ a : Space, 0 ≤ y.ν i ‖a‖) :
    R.real (reaching U ℓ) ≤ R.real (arriving (shell k ℓ r)) +
      (motionCost k ℓ D y i P V r + fieldCost k ℓ D y i r) := by
  have b := (incoming_inside reg y i (by norm_num : (0:ℝ) ≤ 10)).mono
    fun _ j => chamber_cap k ℓ p j
  have o := (occupied_inside reg y i 0 10).mono fun _ j => chamber_cap k ℓ p j
  exact (moving_local reg s c u g l ((y.u i).pos.le.trans p) d v n
    (ae_of_all _ fun t => q t.2.2) b o).trans <| add_le_add le_rfl <| add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (exposure_l2 reg (shell_closed k ℓ r) y i (shell_field n))
        (forceWeight_nonneg k l n.1))

end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
