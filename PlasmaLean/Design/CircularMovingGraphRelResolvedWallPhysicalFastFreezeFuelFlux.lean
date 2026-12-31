/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeFuelPoint

/-! # Regional event ceiling uniformly in time at large charged scattering -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open scoped Classical
open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}



variable {N : ℝ}

theorem Controlled.fuel_flux (c : Controlled d L hi) (h : Chamber d L hi) (f : L ≤ F)
    (v₀ : FuelLimit d N) (n : volume D ≠ ⊤) :
    ∃ H > (0:ℝ), ∃ R ≥ (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ,
      (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H/η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc (0:ℝ) 10,
      Stability.count v.a.p b.P r.cells D t ≤ pairCeiling N * volume.real D + R*η := by
  obtain ⟨Y,y⟩ := h.limit
  obtain ⟨H,u,B,q,z⟩ := c.meter_gap h y
  let I := fun _ : Space => (1:ℝ)
  have l := v₀.1
  have a (i : Fin 6) : 0 ≤ readPrice L D i I := by unfold readPrice; positivity
  refine ⟨H,u,0.676*B*readPrice L D 0 I + (0.0845*N)*B*readPrice L D 1 I,?_,?_⟩
  · have := a 0
    have := a 1
    positivity
  intro η e α m k K r t j
  obtain ⟨X,o,_⟩ := h.full y j
  have s := z η e α m k r t j X o D n
  obtain ⟨m₀,h₀⟩ := s 0 (by norm_num) I continuous_const (fun _ _ _ => rfl)
  obtain ⟨m₁,h₁⟩ := s 1 (by norm_num) I continuous_const (fun _ _ _ => rfl)
  let G : Space → ℝ := fun w => pairCeiling N + 0.676 * meterGap r X t 0 I w +
    (0.0845*N)*meterGap r X t 1 I w
  have i : IntegrableOn (fun _ : Space => pairCeiling N) D := integrableOn_const n
  have v : Stability.count v.a.p b.P r.cells D t ≤ ∫ w in D, G w := by
    apply integral_mono_ae (meter_space r (Operation.events_meter v.a.p b.box) t).integrableOn
      ((i.add (m₀.const_mul _)).add (m₁.const_mul _))
    filter_upwards [ae_restrict_of_ae (v₀.ceiling h f y j o)] with w p
    simpa only [Pi.add_apply,G,meterGap,I,Inventory.read,rawCount,mul_one] using
      bounded_event v.a.p (r.packed_cells.packed t w) b.compatible.2.2.2.1
        v₀.1 (p 0 (.inl rfl)) (p 1 (.inr rfl))
  refine v.trans ?_
  unfold G
  have p : Integrable (fun w => pairCeiling N + 0.676 * meterGap r X t 0 I w) (volume.restrict D) :=
    i.add (m₀.const_mul _)
  rw [integral_add p (m₁.const_mul _),
    integral_add i (m₀.const_mul _),integral_const_mul,integral_const_mul,
    setIntegral_const,smul_eq_mul]
  linarith only [h₀,mul_le_mul_of_nonneg_left h₁ l]

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
