/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorTrace

/-! # Exact agreement of comparison columns outside the moving light cone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}


variable {H' : ℝ → Space}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {s : Realization T e M P D Z L d par angle H' l r₀}

/-- Density agreement suffices. The two magnetic fields may be distinct
on the entire exterior, including the support of the spatial cutoff. -/
def CommonExterior (r : Realization T e M P D Z L d par angle H l r₀)
    (s : Realization T e M P D Z L d par angle H' l r₀) : Prop :=
  ∀ᵐ z ∂Planar.slab T, z.1 < |z.2| → |z.2| ≤ 12 →
    cellsOf L (linePhase r.b r.g) z = cellsOf L (linePhase s.b s.g) z

theorem resting_generator (r : Realization T e M P D Z L d par angle H l r₀)
    (i : Fin 6) (q : Round (cellsOf L (linePhase r.b r.g) z))
    (u : Line.electric H (normalCurrent r) z = 0) :
    normalGenerator e L angle H (linePhase r.b r.g) i z =
      integralTest (place i (scatter angle i (normalSpeed L i)))
        (cellsOf L (linePhase r.b r.g) z) := by
  have v := r.solution.bounds.phase
  change Line.electric H (Kinetic.current e L (linePhase r.b r.g)) z = 0 at u
  rw [normalGenerator_eq v r.sing,u,← cell_moment v,← cell_moment v]
  rw [q.test i (normalResponse_odd (masses_pos i) (E:=0) rfl _),mul_zero,zero_add]

def normalReaction (d : Calibrated) (par : Parameters) (L : ℝ) (g : Densities)
    (i : Fin 6) (z : ℝ × ℝ) := sourceMoment d par (normalInput L i) (cellsOf L g z)

theorem normal_term_eq (r : Realization T e M P D Z L d par angle H l r₀)
    (i : Fin 6) (z : ℝ × ℝ) :
    let g := linePhase r.b r.g
    normalTerm r i z =
      integralTest (fun y => Kinetic.velocity y 2 * normalInput L i y) (cellsOf L g z) *
        deriv instrument z.2 + (normalGenerator e L angle H g i z +
          normalReaction d par L g i z) * instrument z.2 := rfl

theorem normal_term_inside (r : Realization T e M P D Z L d par angle H l r₀)
    (i : Fin 6) (ht : h ≤ 10) (hz : z ∈ front h) :
    normalTerm r i z = normalGenerator e L angle H (linePhase r.b r.g) i z +
      normalReaction d par L (linePhase r.b r.g) i z := by
  obtain ⟨k,l⟩ := instrument_flat ((abs_lt.mpr hz.2).le.trans (hz.1.2.trans ht))
  rw [normal_term_eq,k,l,mul_zero,zero_add,mul_one]

theorem CommonExterior.term (m : CommonExterior r s)
    (u : Untouched r) (v : Untouched s) (i : Fin 6) :
    ∀ᵐ z ∂Planar.slab T, z.1 < |z.2| → normalTerm r i z = normalTerm s i z := by
  filter_upwards [m,u,v] with z k a b h
  rw [normal_term_eq,normal_term_eq]
  by_cases l : |z.2| ≤ 12
  · rw [resting_generator r i (a h l).1 (a h l).2.1,
      resting_generator s i (b h l).1 (b h l).2.1,normalReaction,normalReaction,k h l]
  obtain ⟨y,j⟩ := instrument_off (not_le.mp l)
  rw [j,y,mul_zero,mul_zero,mul_zero,mul_zero]

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
