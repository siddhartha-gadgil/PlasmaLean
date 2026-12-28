/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialNetPlan
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAnchorFlux
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterReleaseEM

/-! # Inverse-length thermal transport bounds for the entire device family -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Device
open Net

variable {τ b Q L : ℝ} (d : Device τ b) {B : Set Space}

/-- The two bounds are particle count and joules per initial electron.
Both constants precede the choice of sensors, scale, perturbation size,
profile and metered representative. They work at every positive cut and time pair. -/
theorem net_transport (reg : Regular B) (ba : closure B ⊆ core d.v.R d.v.z)
    (hL : Q < L) {α : Fin 6 → ℝ} (pos : ∀ i, 0 ≤ α i) (P : Parameters) (N ε C : ℝ) :
    ∃ K J : ℝ, 0 ≤ K ∧ 0 ≤ J ∧ ∀ᶠ Λ : ℝ in atTop,
      ∀ {c P₀ R tol lo hi : ℝ} {s : Sensors} {x : Zone d.a c 1} {y : Zone d.a c 0.9}
        (p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ)
        (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol),
        OnPlan p r (K / (SI.light*Λ)) (J / (SI.light*Λ)) := by
  obtain ⟨_,bd⟩ := d.cap
  let rate (i : Fin 6) (v : ℝ) := α i / v^3
  have h (i) : Measurable (rate i) := by unfold rate; fun_prop
  have sg := (SheetRun.cube_rates pos (show rate = _ from rfl) L).2.2
  obtain ⟨K₁,_,obs⟩ := CompleteRun.observed bd d.wall d.field_continuous.measurable hL h sg P N
    (chargeUnit ε)
  obtain ⟨M,pm,good⟩ := common_collar d.v reg ba
  obtain ⟨m,k⟩ := caps L
  let E := ‖electricUnit ε‖ * K₁
  refine ⟨cost (core d.v.R d.v.z) M (particleCeiling C),
    cost (core d.v.R d.v.z) M (energyCeiling P C E m),
    cost_nonneg _ pm.le (le_max_left _ _),cost_nonneg _ pm.le (le_max_left _ _),?_⟩
  filter_upwards [obs,good,eventually_gt_atTop 0] with Λ o q pl c P₀ R tol lo hi s x y p r
  obtain ⟨u,hu⟩ := o r.run (Dilation.back (SI.light*Λ) ⁻¹' d.W)
  obtain ⟨bad,w⟩ := q
  have mw := d.wall.wall.op.measurableSet.preimage (show Measurable (Dilation.back (SI.light*Λ))
    by unfold Dilation.back; fun_prop)
  exact plan_bound r p pl pm.le mw w (fun _ ht => (r.field_caps d.wall u hu ht).2.2.1) k

theorem net_small (reg : Regular B) (ba : closure B ⊆ core d.v.R d.v.z)
    (hL : Q < L) {α : Fin 6 → ℝ} (pos : ∀ i, 0 ≤ α i) (P : Parameters) (N ε C : ℝ)
    {particles joules : ℝ} (pn : 0 < particles) (pj : 0 < joules) :
    ∀ᶠ Λ : ℝ in atTop,
      ∀ {c P₀ R tol lo hi : ℝ} {s : Sensors} {x : Zone d.a c 1} {y : Zone d.a c 0.9}
        (p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ)
        (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol),
        OnPlan p r particles joules := by
  obtain ⟨K,J,_,_,a⟩ := d.net_transport reg ba hL pos P N ε C
  have scales : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  have small (a : ℝ) {δ : ℝ} (p : 0 < δ) :
      ∀ᶠ Λ : ℝ in atTop, a / (SI.light*Λ) < δ :=
    ((tendsto_const_nhds (x:=a)).div_atTop scales).eventually (gt_mem_nhds p)
  filter_upwards [a,small K pn,small J pj] with Λ u h k c P₀ R tol lo hi s x y p r
  exact (u p r).mono h.le k.le

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
