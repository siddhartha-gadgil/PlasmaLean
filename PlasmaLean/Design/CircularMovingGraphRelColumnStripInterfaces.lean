/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnStripEntropy

/-! # Two-point transport cost of a moving planar front -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.FrontPair
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {a : Preparation} {c e M P D Z L : ℝ} {par : Parameters}
    {α : Fin 6 → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {U V : ℝ → Cell} {X Y₀ : Pulse.Exterior.Profile}

def Smooth (X : Pulse.Exterior.Profile) :=
  ∀ i, ContDiff ℝ 1 (X i) ∧ HasCompactSupport (X i)

theorem inventory_smooth {N : ℝ} (x : Zone a c N) : Smooth (inventory x).profile :=
  fun i => ⟨(inventory x).smooth i,(inventory x).compact i⟩

theorem vacuum_smooth : Smooth 0 :=
  fun _ => ⟨contDiff_const,HasCompactSupport.zero⟩

variable {T : ℝ} {d : Calibrated}
  (r : Realization T e M P D Z L d par (fun i s => α i / s^3) H l r₀)

/-- The two-point strip error with both choices of floor on one and the same planar solution. -/
def Costs : Prop :=
  ∀ (i : Fin 6) (B : ℝ), Uniform T (fun η ρ => joint B η ρ (speciesPhase r i)) ∧
    ∀ v, FloorChoice v → Uniform T (fun η ρ => charge B η ρ (speciesPhase r i) v)

theorem transfer (p : 0 ≤ T) (k : Kato.Sides r X Y₀) (x : Smooth X) (y : Smooth Y₀) :
    Costs r := by
  intro i B
  let R := max (2*L+1) (max (B+1) 0)
  have h : 2*L < R := lt_of_lt_of_le (by linarith : 2*L < 2*L+1) (le_max_left _ _)
  have u : B+1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have v : 0 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have both : ∀ σ : ℝ, |σ| = 1 → Uniform T (fun η ρ => term σ B η ρ (speciesPhase r i)) := by
    intro σ s
    have m : Smooth (if σ < 0 then X else Y₀) := by split <;> assumption
    exact one s p v u (species_meas r i) (m i).1 (m i).2 (k R h σ s i).2
  have j := together (species_meas r i) (both (-1) (by norm_num)) (both 1 abs_one)
  exact ⟨j,fun _ a => entropy (species_meas r i) a j⟩

def WithCosts (a : Preparation) (par : Parameters) (e M P Z L D : ℝ) (α : Fin 6 → ℝ)
    (H : ℝ → Space) (l r₀ : Seed (charges e)) (U V : ℝ → Cell)
    (X Y₀ : Pulse.Exterior.Profile) : Prop :=
  ∃ r : Realization 10 e M P D Z L a.p par (fun i s => α i / s^3) H l r₀,
    let F := linePhase r.b r.g
    let J := Kinetic.current e L F
    (∀ t ∈ Icc 0 10, Kinetic.Tested t e L a.p par (fun i p => α i / ‖p‖^3)
      (Line.electric H J) (Line.magnetic H J) (lineLaunch l r₀ Z) F) ∧
    (∀ᵐ u ∂Planar.slab 10, u.1 < |u.2| → |u.2| < Z-u.1 →
      cellsOf L F u = (if u.2 < 0 then U else V) u.1 ∧
        Line.electric H J u = 0 ∧ Line.magnetic H J u = H u.2) ∧
    Kato.Sides r X Y₀ ∧ Costs r

theorem with_costs (s : Kato.WithStrips a par e M P Z L D α H l r₀ U V X Y₀)
    (x : Smooth X) (y : Smooth Y₀) :
    WithCosts a par e M P Z L D α H l r₀ U V X Y₀ := by
  obtain ⟨m,h,k,j⟩ := s
  exact ⟨m,h,k,j,transfer m (by norm_num) j x y⟩

/-- Both physical pressure steps satisfy N-473 (11), including the vacuum reference. -/
theorem interfaces {x : Zone a c 1} {y : Zone a c 0.9} (h : Shared x y M P)
    (hc : par.c = c) (hq : par.q = 0.01) (ha : M ≤ par.A) (hz : 20 < Z)
    (large : referenceCap e M P D 10 par ≤ L)
    (pos : ∀ i, 0 ≤ α i) {H₁ H₂ : ℝ → Space} (i : Incident D H₁) (j : Incident D H₂) :
    WithCosts a par e M P Z L D α H₁ (plasmaSeed x e) (plasmaSeed y e)
      (inventory x).cell (inventory y).cell (inventory x).profile (inventory y).profile ∧
    WithCosts a par e M P Z L D α H₂ (plasmaSeed y e) (vacuumSeed (charges e))
      (inventory y).cell 0 (inventory y).profile 0 := by
  obtain ⟨q,b⟩ := Kato.interfaces h hc hq ha hz large pos i j
  exact ⟨with_costs q (inventory_smooth x) (inventory_smooth y),
    with_costs b (inventory_smooth y) vacuum_smooth⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.FrontPair
