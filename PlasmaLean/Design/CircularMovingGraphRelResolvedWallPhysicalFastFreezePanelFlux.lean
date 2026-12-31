/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezePanelPoint
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeHotFlux

/-! # Kinetic excess through the measured pulse -/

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



variable {N B : ℝ}

theorem Controlled.panel_flux (c : Controlled d L hi) (h : Chamber d L hi) (f : L ≤ F)
    (v₀ : FuelLimit d N) (n : volume D ≠ ⊤) :
    ∃ H > (0:ℝ), ∃ R ≥ (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ,
      (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H/η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc (0:ℝ) 10,
      Inventory.birth r D t - 3500 * Stability.count v.a.p b.P r.cells D t ≤
        panelIn N * volume.real D + R*η := by
  obtain ⟨Y,y⟩ := h.limit
  obtain ⟨H,u,B,q,z⟩ := c.meter_gap h y
  let I := fun _ : Space => (1:ℝ)
  let G := shellK Collision.D
  let J := shellK Collision.T
  have l := v₀.1
  have a (i : Fin 6) (g : Space → ℝ) : 0 ≤ readPrice L D i g := by unfold readPrice; positivity
  refine ⟨H,u,(1+4.3*N)*B*(readPrice L D 0 I + readPrice L D 1 I +
    (readPrice L D 0 G + readPrice L D 1 J)),?_,?_⟩
  · exact mul_nonneg (by positivity)
      (add_nonneg (add_nonneg (a ..) (a ..)) (add_nonneg (a ..) (a ..)))
  intro η e α m k K r t j
  obtain ⟨X,o,ex⟩ := h.full y j
  have s := z η e α m k r t j X o D n
  obtain ⟨m₀,h₀⟩ := s 0 (by norm_num) I continuous_const (fun _ _ _ => rfl)
  obtain ⟨m₁,h₁⟩ := s 1 (by norm_num) I continuous_const (fun _ _ _ => rfl)
  obtain ⟨m₂,h₂⟩ := s 0 (by norm_num) G (shellK_smooth Collision.positive.1).continuous
    (shell_invariant _)
  obtain ⟨m₃,h₃⟩ := s 1 (by norm_num) J (shellK_smooth Collision.positive.2.1).continuous
    (shell_invariant _)
  have i : IntegrableOn (fun _ : Space => panelIn N) D := integrableOn_const n
  have gg := (meter_space r (Operation.produced_meter v.a.p b.box) t).integrableOn (s:=D)
  have nn := (meter_space r (Operation.events_meter v.a.p b.box) t).integrableOn (s:=D)
  rw [Inventory.birth,Stability.count,← integral_const_mul,← integral_sub gg (nn.const_mul 3500)]
  have a₀ := integral_mono_ae (gg.sub (nn.const_mul 3500))
    (i.add (((m₀.add m₁).add (m₂.add m₃)).const_mul (1+4.3*N)))
  refine le_trans (a₀ ?_) ?_
  · filter_upwards [ae_restrict_of_ae (v₀.ceiling h f y j o),
      ae_restrict_of_ae (h.eligible y j o ex),ae_restrict_of_ae (v₀.heat h f y j o ex)]
      with w p v₁ v₂
    simpa only [Pi.sub_apply,Pi.add_apply,meterGap,I,G,J,Inventory.read,rawCount,mul_one] using
      panel_bounded_excess v.a.p (r.packed_cells.packed t w) b.compatible.2.2.2.1
        v₀.1 (p 0 (.inl rfl)) (p 1 (.inr rfl)) v₁.1 v₂
  rw [integral_add' i (((m₀.add m₁).add (m₂.add m₃)).const_mul _),integral_const_mul,
    integral_add' (m₀.add m₁) (m₂.add m₃),integral_add' m₀ m₁,integral_add' m₂ m₃,
    setIntegral_const,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₀ h₁) (add_le_add h₂ h₃))
    (show 0 ≤ 1+4.3*N by positivity)]

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
