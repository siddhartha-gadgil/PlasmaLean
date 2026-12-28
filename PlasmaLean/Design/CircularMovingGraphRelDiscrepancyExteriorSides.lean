/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorDuration
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorData
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventorySide
public import PlasmaLean.Design.CircularMovingGraphRelCapStopControlled

/-! # Matching homogeneous zones on either side of the interface -/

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

variable {r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n)}
    {c₀ : Coordinates} {u : Realization τ e M P' D Z L a.p P rate B l₀ r₀}
    {E : Spacetime → Values} {m : Fin 6 → Spacetime → Space → ℝ}

variable {b : Space} {J t ξ : ℝ}

theorem axial_bound (c₀ : Coordinates) {w : Space} (hw : w ∈ ball b ξ) :
    |c₀.axial w - c₀.axial b| < ξ := by
  rw [mem_ball,dist_eq_norm] at hw
  unfold Coordinates.axial
  rw [← Coordinates.vertical_inner,← Coordinates.vertical_inner,← inner_sub_right,
    ← map_sub,sub_sub_sub_cancel_right]
  apply lt_of_le_of_lt (abs_real_inner_le_norm ..)
  rwa [Coordinates.vertical_norm,one_mul,c₀.O.norm_map]

def Vanishes (c₀ : Coordinates) (u : Realization τ e M P' D Z L a.p P rate B l₀ r₀)
    (a₀ : Space) (R' T' : ℝ) (E : Spacetime → Values)
    (m : Fin 6 → Spacetime → Space → ℝ) :=
  ∀ᵐ y : Spacetime, y.fst ∈ Ioo 0 T' ∧ y.snd ∈ ball a₀ R' ∧
      y.fst < |c₀.axial y.snd| ∧ |c₀.axial y.snd| < Z-y.fst →
      fieldGap c₀ u E y = 0 ∧ ∀ i, ∀ᵐ p ∂Average.ν L, m i y p = 0

structure Settings (s : Sensors) (P : Parameters) (M P' L c : ℝ) : Prop where
  hc : P.c = c
  hq : P.q = 0.01
  hl : P' ≤ L
  bv : M ≤ s.v.M
  bp : M ≤ P.A
  fast : s.w.χ = Transfer.Window.alphaGate
  plateau : ∀ p ∈ closedBall (0:Space) L, s.v.χ p = 1

theorem Settings.ref (s₀ : Settings s P M P' L c)
    {n : ℝ} {z : Rel.Kernel.Zone a c n} {p : Inventory z} (h : p.Cover M P')
    (ht : t ≤ 10) : ReferenceCell a s P t L p.profile p.cell :=
  ReferenceCell.plasma (Inventory.Cover.enlarge p h le_rfl s₀.hl) s₀.hc s₀.hq ht s₀.bv s₀.bp s₀.fast s₀.plateau

theorem left_quiet {n : ℝ} {z : Rel.Kernel.Zone a c n} {p : Inventory z}
    (u : Realization τ e M P' D Z L a.p P rate B (plasmaSeed z e) r₀)
    (s₀ : Settings s P M P' L c) (h : p.Cover M P') (ten : τ ≤ 10) (ht : t ≤ τ) (pz : 0 < Z)
    (lo : ξ+t < -c₀.axial b) (hi : ξ+t < Z+c₀.axial b) :
    Quiet c₀ u b ξ t p.cell := by
  apply quiet_of_side c₀ u (fun w => w.1-Z < w.2 ∧ w.2 < -w.1) ht
  · filter_upwards [u.left_plasma_to ten s₀.hc s₀.hq s₀.hl h pz] with w g k
    exact g k.1 k.2
  intro v hv w hw
  obtain ⟨x,y⟩ := abs_lt.mp (axial_bound c₀ hw)
  dsimp
  constructor <;> linarith [hv.2]

theorem right_quiet (ht : t ≤ τ)
    (lo : ξ+t < c₀.axial b) (hi : ξ+t < Z-c₀.axial b) {v : ℝ → Cell}
    (side : let J := Kinetic.current e L (linePhase u.b u.g)
      ∀ᵐ y ∂Planar.slab τ, y.1 < y.2 → y.2 < Z-y.1 →
        cellsOf L (linePhase u.b u.g) y = v y.1 ∧
        Line.electric B J y = 0 ∧ Line.magnetic B J y = B y.2) :
    Quiet c₀ u b ξ t v := by
  apply quiet_of_side c₀ u (fun w => w.1 < w.2 ∧ w.2 < Z-w.1) ht
  · filter_upwards [side] with w g k
    exact g k.1 k.2
  intro v hv w hw
  obtain ⟨x,y⟩ := abs_lt.mp (axial_bound c₀ hw)
  dsimp
  constructor <;> linarith [hv.2]

end SheetRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
