/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortChoose

/-! # Apply the uniform angular-rate estimate at the chosen delay -/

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

variable {a : ℝ} {g : Guard A κ} {r : Measurement d}

theorem Calibrated.bound (p : 0 < a) (q : a ≤ 1) (s : |σ| = 1)
    (b : Calibrated j g x i η a (SI.light*Λ)) (ha : 1 ≤ α i.castSucc.castSucc)
    (e : Identifies κ v ε) (u : expand Λ κ.Ω ⊆ shieldInner v W w Λ)
    (m : Measured r y K C) (reg : Cuts.Regular D)
    (f : Process D r.system i P)
    (k : Sample (j.scale (mul_pos light_pos d.length)) x i P)
    (h : ∀ Δ ∈ Ioc (0:ℝ) 1, ∀ z ∈ wide (Gross.region A (SI.light*Λ)) Δ,
      (SI.light*Λ)⁻¹ • z ∈ κ.Ω ∧ ‖B ((SI.light*Λ)⁻¹ • z)‖ ≤ g.H)
    (v' : ∀ Δ ∈ Ioc (0:ℝ) 1, ∀ D : Set Space,
      volume.real (wide (Gross.region A (SI.light*Λ)) Δ ∩ D) ≤ g.C * Δ * (SI.light*Λ)^2) :
    ∃ H : Kinetic.Book → ℝ, Integrable H P ∧
      (∀ᵐ z ∂P, ((quick (Gross.region A (SI.light*Λ)) σ (a / α i.castSucc.castSucc) z).card : ℝ) ≤ H z) ∧
      (∫ z, H z ∂P) ≤ η * (SI.light*Λ)^2 := by
  obtain ⟨δ,o,S,w,l,c⟩ := b
  have y := zero_lt_one.trans_le ha
  have t : a / α i.castSucc.castSucc ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos p y,(div_le_one y).mpr (q.trans ha)⟩
  have z := g.protected e u m (h _ t)
  have a₁ := (mul_le_of_le_one_right light_pos.le t.2).trans l
  obtain ⟨H,I,r,b⟩ := w.uniform o m.preserved reg (mul_pos light_pos d.length)
    t.1 s a₁ ha f k z (v' _ t D)
  rw [mul_div_cancel₀ _ y.ne'] at b
  exact ⟨H,I,r,b.trans (mul_le_mul_of_nonneg_right c (sq_nonneg _))⟩

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
