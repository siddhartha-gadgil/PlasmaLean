/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialExteriorPeriodBody

/-! # A fixed family of exterior measurements on the actual pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
namespace ExteriorPeriod

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

/-- The time-dependent Ampère–Maxwell reading is a magnetic circulation.
Even where a spanning-surface formula is available, the corresponding flux
combines conduction and displacement. The separate vanishing conclusions
below are local to the open exterior. They do not split a flux across a
surface cutting through the plasma. No post-launch sheet trace is assumed. -/
structure Measurement (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    (o : CurvedFace) (Ψ : Space ≃ₜ Space) (δ : ℝ) : Prop where
  strip : Strip v W o Ψ δ
  clear : Clear v W o Ψ δ (SI.light*Λ)
  encloses : ∀ a ∈ Icc (δ/2) δ,
    let J := (SI.light*Λ) • offset o Ψ a
    EnclosesAt v W (SI.light*Λ) J ∧
    ∃ B, Body v W Λ J B ∧ ∀ t ∈ Icc 0 10, ∀ z ∈ r.origins t,
      z ∈ B ∧ ∀ w ∉ B, SI.light*10 < dist z w
  vacuum : ∀ t ∈ Icc 0 10, VacuumField (region v W (SI.light*Λ)) (r.system.B t)
  sources : ∀ t ∈ Icc 0 10, ∀ᵐ z ∂volume.restrict (region v W (SI.light*Λ)),
    Operation.restore r.cells t z = 0 ∧ r.system.current t z = 0 ∧
    Discrepancy.Exterior.cellFlow masses (charges (chargeUnit ε))
      (Operation.restore r.cells t z) = 0
  stationary : ∀ t ∈ Icc 0 10, ∀ z ∈ region v W (SI.light*Λ),
    r.system.E t z = 0 ∧ r.system.B t z = r.system.B 0 z ∧
    HasDerivWithinAt (fun s => r.system.E s z) 0 (Icc 0 10) t ∧
    HasDerivWithinAt (fun s => r.system.B s z) 0 (Icc 0 10) t
  reading : ∀ t ∈ Icc 0 10, ∀ a ∈ Icc (δ/2) δ,
    ZeroPeriod ((SI.light*Λ) • offset o Ψ a) (r.system.B t)
  versions : ∀ t ∈ Icc 0 10, ∀ F : Space → Space,
    ContinuousOn F (region v W (SI.light*Λ)) →
    F =ᵐ[volume.restrict (region v W (SI.light*Λ))] r.system.B t →
    ∀ a ∈ Icc (δ/2) δ, ZeroPeriod ((SI.light*Λ) • offset o Ψ a) F

theorem measurement (h : Strip v W o Ψ δ)
    (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (ch : Continuous H) (zero : ZeroPeriod (torusMap v.S v.w) (H + v.correction.Y))
    (u : r.Undisturbed) (he : 0 < ε) (pl : 0 < Λ)
    (clear : Clear v W o Ψ δ (SI.light*Λ)) : Measurement r o Ψ δ := by
  refine ⟨h,clear,?_,fun _ ht => spatial u w pl ht,fun _ ht => empty r w.wall.op pl ht,
    fun _ ht _ hz => static u ht hz,
    fun _ ht _ ha => period h w ch zero u he pl clear ht ha,
    fun _ ht _ cf ae _ ha => continuous_period h w ch zero u he pl clear ht ha cf ae⟩
  intro a ha
  have e := (h.encloses a ⟨(half_pos h.pos).trans_le ha.1,ha.2⟩).scale (mul_pos light_pos pl)
  obtain ⟨B,b⟩ := body_exists w pl e (clear a ha)
  exact ⟨e,B,b,fun _ ht _ hz => b.sources r w pl ht hz⟩

end ExteriorPeriod
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
