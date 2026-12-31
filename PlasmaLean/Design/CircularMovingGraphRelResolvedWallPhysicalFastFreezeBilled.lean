/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeBudget

/-! # A regional bill restricted to the possibly reacting part -/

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



theorem discount_split (r : Physical d L hi α K) (m : MeasurableSet D)
    (U : Set Space) (p : t ∈ Icc (0:ℝ) 10) :
    alphaEnergy v.a.p r.cells U t = alphaEnergy v.a.p r.cells (U ∩ D) t +
      alphaEnergy v.a.p r.cells (U \ D) t ∧
    Stability.burn v.a.p b.P r.cells (U \ D) t ≤ Stability.burn v.a.p b.P r.cells U t := by
  have k := Operation.events_meter (P:=b.P) (L:=L) v.a.p b.box
  have g : 0 ≤ Stability.burn v.a.p b.P r.cells (D ∩ U) t :=
    intervalIntegral.integral_nonneg p.1 (fun s _ => integral_nonneg
      fun z => (k.bound _ (r.packed_cells.packed s z)).1)
  have e : Stability.burn v.a.p b.P r.cells U t =
      Stability.burn v.a.p b.P r.cells (D ∩ U) t +
      Stability.burn v.a.p b.P r.cells (Dᶜ ∩ U) t := split_meter r k p m U
  rw [sdiff_eq,inter_comm U Dᶜ,inter_comm U D,e]
  exact ⟨split_meter r (Operation.deposit_meter _ b.box) p m U,le_add_of_nonneg_left g⟩

theorem Controlled.discount_billed (c : Controlled d L hi) (h : Chamber d L hi)
    (f : L ≤ F) (ma : MeasurableSet A) (q : Quiet d A)
    (m : MeasurableSet D) (n : volume D ≠ ⊤) :
    ∃ H > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ,
      (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc (0:ℝ) 10,
        let A₀ := alphaEnergy v.a.p r.cells D t
        let R₀ := Stability.burn v.a.p b.P r.cells D t
        A₀ ≤ (2636.4 * volume.real (D \ expand Λ A) + η)*t ∧
        A₀ - 3500 * R₀ ≤ (270.4 * volume.real (D \ expand Λ A) + η)*t := by
  have a : MeasurableSet (expand Λ A) := ma.preimage (by fun_prop)
  obtain ⟨H,u,w⟩ := c.quiet_budget h f ma q (m.inter a)
    (measure_ne_top_of_subset inter_subset_left n) inter_subset_right
  obtain ⟨H',_,v₀⟩ := Inventory.billed_rate (m.diff a)
    (measure_ne_top_of_subset sdiff_subset n) c h f
  refine ⟨4*max H H',mul_pos (by norm_num) (lt_max_of_lt_left u),?_⟩
  intro η e α j k K r t p
  have i : η/2 ∈ Ioc (0:ℝ) 1 := ⟨half_pos e.1,(half_lt_self e.1).le.trans e.2⟩
  have o (n) (g : n ≠ (5:Fin 6)) : max H H' / (η/2)^2 ≤ α n :=
    (show max H H' / (η/2)^2 = 4*max H H'/η^2 by ring).trans_le (k n g)
  have l := (abs_le.mp (w _ i α j (fun i g =>
    (div_le_div_of_nonneg_right (le_max_left ..) (sq_nonneg _)).trans (o i g)) r t p).2).2
  obtain ⟨_,x,y⟩ := v₀ _ i α j (fun i g =>
    (div_le_div_of_nonneg_right (le_max_right ..) (sq_nonneg _)).trans (o i g)) r t p
  obtain ⟨z,s⟩ := discount_split r a D p
  exact ⟨by linarith only [l,x,z],by linarith only [l,y,z,s]⟩

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
