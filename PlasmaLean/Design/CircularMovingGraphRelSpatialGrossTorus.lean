/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossRatio

/-! # A physical gross transport certificate on a marked torus -/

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


namespace Gross

variable {a : Rel.Kernel.Preparation} {c D : ℝ} {x : Rel.Kernel.Zone a c 1}
    {R z : ℝ → ℝ → ℝ} {W : Set Space} {s : SI.System W} {g : Signals}

/-- The geometric surface, locally measured phase and absolute exports
are all taken on the very same marked cell. -/
structure Torus (x : Zone a c 1) (R z : ℝ → ℝ → ℝ) (s : SI.System W)
    (g : Signals) (D : ℝ) : Prop where
  embedded : EmbeddedTorus (D • R) (D • z)
  phase_trace : Flat s (torusMap (D • R) (D • z)) (phase x)
  exact_totals : Exact x (torusMap R z) (core R z) g D

def Small (x : Zone a c 1) (R z : ℝ → ℝ → ℝ) (D frac joules : ℝ) : Prop :=
  (∀ i, countCost x (torusMap R z) (core R z) i / D ≤ frac) ∧
  energyCost x (torusMap R z) (core R z) / D ≤ joules

theorem small (x : Zone a c 1) (R z : ℝ → ℝ → ℝ)
    {frac joules : ℝ} (pn : 0 < frac) (pj : 0 < joules) :
    ∀ᶠ D : ℝ in atTop, Small x R z D frac joules := by
  have k (Z : ℝ) {δ : ℝ} (p : 0 < δ) : ∀ᶠ D : ℝ in atTop, Z/D ≤ δ :=
    (((tendsto_const_nhds (x:=Z)).div_atTop tendsto_id).eventually
      (gt_mem_nhds p)).mono (fun _ h => h.le)
  have n (i : PulseSpecies) := k (countCost x (torusMap R z) (core R z) i) pn
  filter_upwards [n .deuterium,n .tritium,n .electron,
    k (energyCost x (torusMap R z) (core R z)) pj] with D h f e q
  exact ⟨fun i => by cases i <;> assumption,q⟩

theorem Torus.limited (h : Torus x R z s g D) (e : EmbeddedTorus R z)
    {frac joules : ℝ} (m : Small x R z D frac joules) :
    Limited x (torusMap (D • R) (D • z)) (region (core R z) D) g frac joules := by
  rw [torusMap_dilate]
  exact h.exact_totals.limited e.toPeriodicC2Torus.contDiff_torusMap m.1 m.2

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {y : Rel.Kernel.Zone a c 0.9}

open Spatial

variable {P : Parameters} {P₀ R₀ N Q L C Λ : ℝ} {s₀ : Sensors}
  {rate : Fin 6 → ℝ → ℝ}

variable (r : MeteredRun v H x y ε P P₀ R₀ N Q L s₀ rate W C Λ tol)


theorem torus (e : EmbeddedTorus R z) (pl : 0 < Λ) (pa : 0 < volume.real (core R z))
    (face : range (torusMap ((SI.light*Λ) • R) ((SI.light*Λ) • z)) ⊆
      quietCore v (SI.light*Λ))
    (sub : region (core R z) (SI.light*Λ) ⊆ quietCore v (SI.light*Λ)) :
    Torus x R z r.system r.input.state.signals (SI.light*Λ) := by
  have pd := mul_pos light_pos pl
  exact ⟨embedded_dilate e pd,flat r pl face,exact_totals _ _ _ _ _ pd pa
    (launch r pl (e.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn
      _).measurableSet sub)⟩

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
