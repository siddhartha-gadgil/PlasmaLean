/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierRealized
public import PlasmaLean.Design.CircularMovingGraphRelColumnGradientCompact

/-! # Two-point variation at the plasma step and the vacuum step -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Multiplier

open Absorption
open Change.Harmonic

variable {a : Preparation} {c e M P D Z L : ℝ} {par : Parameters}
    {α : Fin 6 → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {U V : ℝ → Cell} {X Y₀ : Pulse.Exterior.Profile}

open FrontPair

def WithVariation (a : Preparation) (par : Parameters) (e M P Z L D : ℝ) (α : Fin 6 → ℝ)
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
    Kato.Sides r X Y₀ ∧ Costs r ∧
    (∃ B : ℝ, 0 ≤ B ∧ Translations r α B) ∧
    ∃ C : ℝ, 0 ≤ C ∧ Variation.UniformGradient r α C

theorem with_variation (s : WithCosts a par e M P Z L D α H l r₀ U V X Y₀)
    (p : ∀ i, 0 ≤ α i) (cl : RegularSeed l) (cr : RegularSeed r₀) :
    WithVariation a par e M P Z L D α H l r₀ U V X Y₀ := by
  obtain ⟨r,h,k,j,u⟩ := s
  obtain ⟨B,b,_,v⟩ := realized r α p (fun _ _ _ => rfl) cl cr (fun i R => (u i R).1)
  have w : 0 ≤ Variation.chainCost B :=
    mul_nonneg (mul_nonneg Variation.factor_pos.le Variation.slope_pos.le) b
  exact ⟨r,h,k,j,u,⟨_,w,v⟩,Variation.gradient_estimate r w v⟩

/-- N-473 (4) and (13) hold on the same two columns as the tested equations,
the exterior identities and the front strip bounds. -/
theorem interfaces {x : Zone a c 1} {y : Zone a c 0.9} (h : Shared x y M P)
    (hc : par.c = c) (hq : par.q = 0.01) (ha : M ≤ par.A) (hz : 20 < Z)
    (large : referenceCap e M P D 10 par ≤ L)
    (pos : ∀ i, 0 ≤ α i) {H₁ H₂ : ℝ → Space} (i : Incident D H₁) (j : Incident D H₂) :
    WithVariation a par e M P Z L D α H₁ (plasmaSeed x e) (plasmaSeed y e)
      (inventory x).cell (inventory y).cell (inventory x).profile (inventory y).profile ∧
    WithVariation a par e M P Z L D α H₂ (plasmaSeed y e) (vacuumSeed (charges e))
      (inventory y).cell 0 (inventory y).profile 0 := by
  obtain ⟨u,v⟩ := FrontPair.interfaces h hc hq ha hz large pos i j
  exact ⟨with_variation u pos (regular_plasma x e) (regular_plasma y e),
    with_variation v pos (regular_plasma y e) (regular_empty e)⟩

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
