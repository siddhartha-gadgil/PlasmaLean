/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoInventorySides

/-! # Removing the fixed-width errors in the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {a : Preparation} {c e M P D Z L : ℝ} {par : Parameters}
    {α : Fin 6 → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {U V : ℝ → Cell} {X Y₀ : Pulse.Exterior.Profile}

/-- The original interface conclusions and all front estimates on the same realization. -/
def WithStrips (a : Preparation) (par : Parameters) (e M P Z L D : ℝ) (α : Fin 6 → ℝ)
    (H : ℝ → Space) (l r₀ : Seed (charges e)) (U V : ℝ → Cell)
    (X Y₀ : Pulse.Exterior.Profile) : Prop :=
  ∃ r : Realization 10 e M P D Z L a.p par (fun i s => α i / s^3) H l r₀,
    let F := linePhase r.b r.g
    let J := Kinetic.current e L F
    (∀ t ∈ Icc 0 10, Kinetic.Tested t e L a.p par (fun i p => α i / ‖p‖^3)
      (Line.electric H J) (Line.magnetic H J) (lineLaunch l r₀ Z) F) ∧
    (∀ᵐ u ∂Planar.slab 10, u.1 < |u.2| → |u.2| < Z-u.1 →
      cellsOf L F u = (if u.2 < 0 then U else V) u.1 ∧
        Line.electric H J u = 0 ∧ Line.magnetic H J u = H u.2) ∧ Sides r X Y₀

theorem with_strips (h : Interface a par e M P Z L D α H l r₀ U V)
    (clear : 20 < Z) (pos : ∀ i, 0 ≤ α i) (pl : 0 ≤ L) (cap : P ≤ L)
    (x : Exterior 10 P U X) (y : Exterior 10 P V Y₀) :
    WithStrips a par e M P Z L D α H l r₀ U V X Y₀ := by
  obtain ⟨r,k,q⟩ := h
  exact ⟨r,k,q,both r (by linarith) pos pl cap x y
    (q.mono fun u hu l m => (hu l m).1)⟩

/-- Both pressure steps, both wave directions, all six gases and both radial weights. -/
theorem interfaces {x : Zone a c 1} {y : Zone a c 0.9} (h : Shared x y M P)
    (hc : par.c = c) (hq : par.q = 0.01) (ha : M ≤ par.A) (hz : 20 < Z)
    (large : referenceCap e M P D 10 par ≤ L)
    (pos : ∀ i, 0 ≤ α i) {H₁ H₂ : ℝ → Space} (i : Incident D H₁) (j : Incident D H₂) :
    WithStrips a par e M P Z L D α H₁ (plasmaSeed x e) (plasmaSeed y e)
      (inventory x).cell (inventory y).cell (inventory x).profile (inventory y).profile ∧
    WithStrips a par e M P Z L D α H₂ (plasmaSeed y e) (vacuumSeed (charges e))
      (inventory y).cell 0 (inventory y).profile 0 := by
  have cap := (referenceCap_lt _ _ _ _ _ _).le.trans large
  have pl : 0 ≤ L := (show (0:ℝ) ≤ 215000 by norm_num).trans
    ((le_max_left _ _).trans (h.reach.trans cap))
  obtain ⟨p,q⟩ := h.interfaces hc hq ha (by linarith : 0 < Z) large pos i j
  exact ⟨with_strips p hz pos pl cap (inventory_exterior h.inner) (inventory_exterior h.outer),
    with_strips q hz pos pl cap (inventory_exterior h.outer) (empty_exterior 10 P)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
