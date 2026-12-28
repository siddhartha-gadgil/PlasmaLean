/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedShield
public import PlasmaLean.Design.CircularMovingGraphRelColumnRealize
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRun
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyTubePrefix
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLaunchShield
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventorySide
public import PlasmaLean.Design.CircularMovingGraphRelCapStopControlled

/-! # A common calibration for both pressure sheets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


variable {amp : ℕ → ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Average (Spacetime)
variable {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {s : Sensors} {C₀ : ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
namespace SheetRun
variable {τ M P' D Z : ℝ} {B : ℝ → Space} {l₀ r₀ : Seed (charges e)}
    {C : ℝ} {S : ℝ} {a₀ : Space} {R' T' : ℝ} {I O : Set Space} {y₀ : Space}

open Pulse.Discrepancy.Comparison Column.Change

variable {w : Space} {c₀ : Coordinates}
    {r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n)}
    {p₁' : Inventory x} {p₂' : Inventory y}


/-- Choose common momentum, density and field ceilings before choosing
the kinetic stop or taking the subsequence of physical launch points. -/
theorem calibration (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9) :
    ∃ M P' D : ℝ, 0 < M ∧ max 215000 Transfer.Sensors.reach ≤ P' ∧
      (inventory x).Cover M P' ∧ (inventory y).Cover M P' ∧ TraceBound v H i o Ψ D := by
  obtain ⟨X,u,h⟩ := Inventory.cover (inventory x)
  obtain ⟨Y,v,g⟩ := Inventory.cover (inventory y)
  obtain ⟨D,t⟩ := trace_bound wall
  exact ⟨max 1 (max X Y),max (max 215000 Transfer.Sensors.reach) (max u v),D,
    lt_of_lt_of_le zero_lt_one (le_max_left ..),le_max_left ..,
    Inventory.Cover.enlarge _ h (by grind) (by grind),
    Inventory.Cover.enlarge _ g (by grind) (by grind),t⟩

theorem settings (hc : P.c = c) (hq : P.q = 0.01) (P' : ℝ)
    (bp : M ≤ P.A) (e D : ℝ)
    (large : referenceCap e M P' D 10 P ≤ L)
    {M' F : ℝ} (p : 0 ≤ M') (h : Rel.Collision.A + 7000 ≤ F) (amp : P.A ≤ M') (fl : L ≤ F) :
    Settings (Sensors.radial M' p F h) P M P' L c :=
  ⟨hc,hq,((referenceCap_lt ..).trans_le large).le,bp.trans amp,bp,rfl,
    fun z hz => Transfer.Window.outer_plateau _ p F z ((mem_closedBall_zero_iff.mp hz).trans fl)⟩

theorem flat_sides {b : ℕ → Space}
    (left : FixedSide Λ b (PhaseData.core v.R v.z) I)
    (right : FixedSide Λ b (PhaseData.core v.S v.w) O)
    (flat : (I = univ ∨ I = ∅) ∧ (O = univ ∨ O = ∅)) :
    (I = univ ∧ O = univ) ∨ (I = ∅ ∧ O = univ) ∨ (I = ∅ ∧ O = ∅) := by
  obtain ⟨z,l,t⟩ := (left.and right).exists
  obtain ⟨n,u,w⟩ := (l.and t).exists
  have h : z ∈ I → z ∈ O := fun m => w.mp (v.dom.nested (u.mpr m))
  grind

end SheetRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
