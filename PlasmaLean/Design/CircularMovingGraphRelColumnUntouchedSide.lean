/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnUntouched
public import PlasmaLean.Design.CircularMovingGraphRelColumnCellVacuum
public import PlasmaLean.Design.CircularMovingGraphRelColumnPrepareFits

/-! # The plasma and vacuum sides of a planar launch -/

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

open Kernel.Local.Reaction Planar
open Average (Spacetime)


variable {T e M P D Z L A : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {V : ℝ → Cell} {χ : Pulse.Exterior.Profile} {ψ : ℝ × Space → ℝ}

theorem seedCell_vacuum (q : Fin 6 → ℝ) : seedCell (vacuumSeed q) = 0 := by
  apply Lp.ext
  exact (seedCell_ae _).trans (Lp.coeFn_zero ℝ 1 Species.μ).symm

namespace Realization

theorem side (v : r.Reference V χ) {a : ℝ} (ha : |a| = Z/2)
    (start : V 0 = seedCell (if a < 0 then l else r₀)) :
    let J := Kinetic.current e L (linePhase r.b r.g)
    ∀ᵐ z ∂Planar.slab T, |z.2-a| + z.1 < Z/2 →
      cellsOf L (linePhase r.b r.g) z = V z.1 ∧
      Line.electric H J z = 0 ∧ Line.magnetic H J z = H z.2 := by
  intro J
  have t : ∀ᵐ z ∂Planar.slab T, z.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [r.untouched v ha start,r.solution.identify,t] with z k y ht hz
  obtain ⟨i,b⟩ := k hz
  have u := r.cone_free ha (x:=z.2 • axis) ht.1.le (by
    rw [← sub_smul,norm_smul,Real.norm_eq_abs,axis_norm,mul_one]
    exact hz)
  rw [show (z.2 • axis) 2 = z.2 by simp [axis,coord] ] at u
  have w : (Line.electric 0 J z,Line.magnetic 0 J z) = (0,0) := y.symm.trans b
  rw [Prod.mk.injEq] at w
  rw [(Line.split H J z).1,(Line.split H J z).2,w.1,w.2,add_zero,add_zero]
  exact ⟨i,u⟩

theorem right_vacuum (s : Realization T e M P D Z L d par angle H l
    (vacuumSeed (charges e))) :
    let J := Kinetic.current e L (linePhase s.b s.g)
    ∀ᵐ z ∂Planar.slab T, z.1 < z.2 → z.2 < Z-z.1 →
      cellsOf L (linePhase s.b s.g) z = 0 ∧
      Line.electric H J z = 0 ∧ Line.magnetic H J z = H z.2 := by
  intro J
  have pos : 0 ≤ Z/2 := div_nonneg s.pz (by norm_num)
  have i := s.side s.vacuum (abs_of_nonneg pos) (by
    rw [ite_eq_right (not_lt.mpr pos),seedCell_vacuum]; rfl)
  filter_upwards [i] with z e lo hi
  exact e (by rw [← lt_sub_iff_add_lt,abs_lt]; constructor <;> linarith)

end Realization

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
