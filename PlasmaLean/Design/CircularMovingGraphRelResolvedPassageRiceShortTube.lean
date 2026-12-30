/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortWidth

/-! # A fixed protected collar and an angular-rate independent field bound -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}

variable {k : Preparation} {j : Chart A X} {ξ : Zone k c 1} {δ η : ℝ}

open Detector
variable {B : Space → Space} {κ : Collar B} {U : Set Space} {N C H K : ℝ}

/-- The geometry and field cap are chosen on the reference surface,
before deciding the angular strengths or solving for any trajectory. -/
structure Guard (A : Set Space) {B : Space → Space} (κ : Collar B) where
  C : ℝ
  H : ℝ
  volume_pos : 0 < C
  field_pos : 0 ≤ H
  small : ∀ᶠ ℓ in atTop, ∀ Δ ∈ Ioc (0:ℝ) 1, ∀ D : Set Space,
    volume.real (wide (Gross.region A ℓ) Δ ∩ D) ≤ C * Δ * ℓ^2
  safe : ∀ᶠ ℓ in atTop, ∀ Δ ∈ Ioc (0:ℝ) 1, ∀ z ∈ wide (Gross.region A ℓ) Δ,
    ℓ⁻¹ • z ∈ κ.Ω ∧ ‖B (ℓ⁻¹ • z)‖ ≤ H

theorem guard (a : Cuts.Regular A) (m : frontier A ⊆ κ.sheet) :
    Nonempty (Guard A κ) := by
  have r := a.bd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨d,p,b⟩ := r.exists_cthickening_subset_open κ.domain (fun z i => (m i).1)
  obtain ⟨H,l⟩ := r.cthickening.exists_bound_of_continuousOn (κ.field.mono b)
  obtain ⟨C,e,f⟩ := band_volume a
  refine ⟨⟨C,|H|,e,abs_nonneg _,f,?_⟩⟩
  have y := light_pos
  filter_upwards [eventually_ge_atTop (3*SI.light/d)] with ℓ h
  have o := lt_of_lt_of_le (by positivity : 0 < 3*SI.light/d) h
  intro Δ q z i
  have u : 3*(SI.light*Δ)/ℓ ≤ d := by
    rw [div_le_iff₀ o]
    have k := (div_le_iff₀ p).mp h
    nlinarith [q.2]
  have x := (thickening_subset_cthickening _ _).trans (cthickening_mono u (frontier A))
  have k : ℓ⁻¹ • z ∈ cthickening d (frontier A) := x (width_small o i)
  exact ⟨b k,(l _ k).trans (le_abs_self _)⟩

def Protected (A : Set Space) (Y : SI.System U) (v : Device τ β)
    (W : Set Space) (w Λ H : ℝ) : Prop :=
  A ⊆ protectedSI v W w Λ ∧ ∀ t : ℝ, ∀ z ∈ A, Y.E t z = 0 ∧ ‖Y.B t z‖ ≤ H

theorem Guard.protected {r : Measurement d} (g : Guard A κ)
    (e : Identifies κ v ε) (q : expand Λ κ.Ω ⊆ shieldInner v W w Λ)
    (m : Measured r y K C)
    (s : ∀ z ∈ wide (Gross.region A (SI.light*Λ)) Δ,
      (SI.light*Λ)⁻¹ • z ∈ κ.Ω ∧ ‖B ((SI.light*Λ)⁻¹ • z)‖ ≤ g.H) :
    Protected (wide (Gross.region A (SI.light*Λ)) Δ) r.system v W w Λ g.H := by
  constructor
  · intro z p
    exact physical_region d.length q ⟨_,(s _ p).1,smul_inv_smul₀ (mul_pos light_pos d.length).ne' z⟩
  intro t z p
  obtain ⟨a,b⟩ := aligned m e q t z (s _ p).1
  exact ⟨a,b.symm ▸ (s _ p).2⟩

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
