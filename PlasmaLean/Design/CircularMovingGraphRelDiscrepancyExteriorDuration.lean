/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventorySide

/-! # Exact plasma states outside the incoming light cones -/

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

variable {a : Preparation} {c N t : ℝ} {z : Zone a c N}

open Kernel.Local.Reaction Planar Pulse.Exterior

variable {e M P D Z L τ : ℝ} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization τ e M P D Z L a.p par angle H l r₀)
    {p : Inventory z}

namespace Realization

theorem plasma_to (ten : τ ≤ 10) (hc : par.c = c) (hq : par.q = 0.01) (hl : P ≤ L)
    (h : p.Cover M P) : r.Reference p.cell p.profile := by
  refine ⟨p.continuous,p.smooth,p.compact,p.radial,fun s _ => p.cell_ae s,?_⟩
  intro s hs
  have j := Icc_subset_Icc_right ten (Ioo_subset_Icc_self hs)
  have b : Box M (p.cell s) := by
    filter_upwards [p.cell_ae s] with y w
    rw [w]
    exact h.density s j y
  have m : M ≤ r.s.v.M := (le_add_of_nonneg_right
    (mul_nonneg r.pt.le r.src.safe.growth)).trans r.box
  apply p.ode hc hq (Ioo_subset_Ioo_right ten hs) (b.mono m) (b.mono r.fuel) r.fast
  filter_upwards [p.cell_ae s] with y w
  by_cases k : y.2 ∈ closedBall (0:Space) P
  · rw [r.plateau _ (closedBall_subset_closedBall hl k),one_mul]
  rw [w,h.support s j y k,mul_zero]

theorem left_plasma_to (v : Realization τ e M P D Z L a.p par angle H
    (plasmaSeed z e) r₀) (ten : τ ≤ 10) (hc : par.c = c) (hq : par.q = 0.01) (hl : P ≤ L)
    (h : p.Cover M P) (hz : 0 < Z) :
    let J := Kinetic.current e L (linePhase v.b v.g)
    ∀ᵐ y ∂Planar.slab τ, y.1-Z < y.2 → y.2 < -y.1 →
      cellsOf L (linePhase v.b v.g) y = p.cell y.1 ∧
      Line.electric H J y = 0 ∧ Line.magnetic H J y = H y.2 := by
  intro J
  have pos : 0 < Z/2 := half_pos hz
  have i := v.side (v.plasma_to ten hc hq hl h)
    (show |-(Z/2)| = Z/2 by rw [abs_neg,abs_of_pos pos])
    (by rw [ite_eq_left (neg_neg_of_pos pos),p.origin])
  filter_upwards [i] with y m lo hi
  exact m (by rw [← lt_sub_iff_add_lt,abs_lt]; constructor <;> linarith)

theorem right_plasma_to (v : Realization τ e M P D Z L a.p par angle H
    l (plasmaSeed z e)) (ten : τ ≤ 10) (hc : par.c = c) (hq : par.q = 0.01) (hl : P ≤ L)
    (h : p.Cover M P) :
    let J := Kinetic.current e L (linePhase v.b v.g)
    ∀ᵐ y ∂Planar.slab τ, y.1 < y.2 → y.2 < Z-y.1 →
      cellsOf L (linePhase v.b v.g) y = p.cell y.1 ∧
      Line.electric H J y = 0 ∧ Line.magnetic H J y = H y.2 := by
  intro J
  have pos : 0 ≤ Z/2 := div_nonneg v.pz (by norm_num)
  have i := v.side (v.plasma_to ten hc hq hl h)
    (abs_of_nonneg pos) (by rw [ite_eq_right (not_lt.mpr pos),p.origin])
  filter_upwards [i] with y m lo hi
  exact m (by rw [← lt_sub_iff_add_lt,abs_lt]; constructor <;> linarith)

end Realization

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
