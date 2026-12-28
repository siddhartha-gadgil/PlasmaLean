/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityCells

/-! # Joint nonlinear stability through the terminal time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

/-- Maxwell energy, six-species phase energy and cell discrepancy
at every time, including both endpoints. Cell discrepancy can bound
a nonlinear readout before integration over space. -/
structure Resolved (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
    (u : ℝ → Space → Cell) (Y : Pulse.Exterior.Profile) (V : ℝ → Cell)
    (D : Set Space) (B : ℝ) : Prop where
  field : ∀ t ∈ Icc (0:ℝ) 10,
    (∫ z in D, ‖(Stability.field r t - (r.run 0).u₀) z‖^2) ≤ B
  phase : ∀ t ∈ Icc (0:ℝ) 10, AtTime u Y D L (6*B) t
  cells : ∀ t ∈ Icc (0:ℝ) 10, CellsClose u V D t (Species.μ.real (allSlots L)*(6*B))

theorem Squared.resolved {D : Set Space} {B : ℝ} (est : Squared r Y D B)
    (ref : ReferenceCell a s P 10 L Y V') (md : MeasurableSet D) (fd : volume D ≠ ⊤)
    (p : 0 ≤ P.A+10*N) (c : Continuous H) (sg : Sample.Singular L rate)
    (tr : Traced r u) : Resolved r u Y V' D B := by
  have a := est.every ref md fd p c sg tr
  exact ⟨est.field,a,fun t ht => (a t ht).cells ref fd tr ht⟩

def Both (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
    (u : ℝ → Space → Cell) (B : ℝ) : Prop :=
  Resolved r u (inventory x).profile (inventory x).cell (scaledInner v Λ) B ∧
  Resolved r u (inventory y).profile (inventory y).cell (scaledOuter v Λ \ scaledInner v Λ) B

/-- The same trace works simultaneously in both regions and for
all times. These bounds hold for every trace satisfying the kinetic
identities, with no choice of favourable time representatives. -/
theorem Through.both {B : ℝ} (est : Through r B) (cfg : Settings s P M P' L c)
    (h : Column.Shared x y M P') (p : 0 ≤ P.A+10*N)
    (ch : Continuous H) (sg : Sample.Singular L rate)
    (pl : 0 < Λ) (tr : Traced r u) : Both r u B := by
  have m : Measurable (Dilation.back Λ) := by unfold Dilation.back; fun_prop
  have mi := (Cuts.regular_core v.dom.inner v.dom.ci).op.measurableSet.preimage m
  have mo := (Cuts.regular_core v.dom.outer v.dom.co).op.measurableSet.preimage m
  have fi : volume (scaledInner v Λ) ≠ ⊤ :=
    (measure_lt_top_mono subset_closure (Dilation.scale_compact pl v.dom.ci).measure_lt_top).ne
  have fo : volume (scaledOuter v Λ) ≠ ⊤ :=
    (measure_lt_top_mono subset_closure (Dilation.scale_compact pl v.dom.co).measure_lt_top).ne
  exact ⟨est.1.resolved (cfg.ref h.inner le_rfl) mi fi p ch sg tr,
    est.2.resolved (cfg.ref h.outer le_rfl) (mo.diff mi)
      (ne_top_of_le_ne_top fo (measure_mono sdiff_subset)) p ch sg tr⟩

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
