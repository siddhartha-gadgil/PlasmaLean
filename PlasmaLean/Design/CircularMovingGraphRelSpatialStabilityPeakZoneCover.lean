/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakZoneFuel

/-! # The common inventory box from fuel monotonicity and transfer growth -/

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

open Kernel.Local.Reaction Pulse.Exterior

namespace Inventory

variable (p : Inventory z)

variable {P : Parameters} {s : Transfer.Sensors}

open Rel.Transfer (Sensors)
variable {A N₀ R : ℝ} {pa : 0 ≤ A}

theorem slope_control (h : ∀ y, value p.profile 0 y ≤ A)
    (b : CommonNet pa N₀) (n : 0 ≤ N₀)
    (r : max 215000 Sensors.reach ≤ R) (ht : t ∈ Ioo 0 10) :
    let P := commonParameters z.fit pa
    ∀ᵐ y ∂Species.μ, dt p.profile t y ≤ N₀ + Sensors.growth a.p P ∧
      (y.2 ∉ closedBall (0:Space) R → dt p.profile t y ≤ 0) := by
  intro P
  have j : Ceiling fuels P.A (p.cell t) := p.fuel_cap h (Ioo_subset_Icc_self ht)
  obtain ⟨s,c⟩ := p.current_law rfl rfl ht j
  have pos : ∀ᵐ y ∂Species.μ, 0 ≤ p.cell t y := by
    filter_upwards [p.cell_ae t] with y e
    rw [e]
    exact mul_nonneg (density_nonneg z) ((p y.1).nonneg t (Ioo_subset_Icc_self ht) y.2)
  have d := (s.theta a.p).bound t (p.cell t)
  filter_upwards [c,s.gain_upper a.p P t ((le_max_right ..).trans r) (p.cell t),
    b z.fit pos,net_radius P (p.cell t)] with y e gain bx off
  rw [e]
  refine ⟨add_le_add ((mul_le_mul_of_nonneg_left bx.2 d.1).trans
    (mul_le_of_le_one_left n d.2)) gain.1,?_⟩
  intro hy
  have high := (not_le.mp (mt mem_closedBall_zero_iff.mpr hy)).le
  rw [off (((le_max_left ..).trans r).trans high),mul_zero,zero_add]
  exact gain.2 (Or.inr hy)

theorem uniform_cover (h : ∀ y, value p.profile 0 y ≤ A ∧
    (y.2 ∉ closedBall (0:Space) R → value p.profile 0 y = 0))
    (b : CommonNet pa N₀) (n : 0 ≤ N₀) (r : max 215000 Sensors.reach ≤ R) :
    let P := commonParameters z.fit pa
    p.Cover (A + 10 * (N₀ + Sensors.growth a.p P)) R := by
  intro P
  let D := N₀ + Sensors.growth a.p P
  have pd : 0 ≤ D := add_nonneg n (Sensors.growth_nonneg ..)
  have q (s) (hs : s ∈ Ioo (0:ℝ) 10) := p.slope_control (fun y => (h y).1) b n r hs
  constructor
  · intro s hs y
    refine ⟨mul_nonneg (density_nonneg z) ((p y.1).nonneg s hs y.2),?_⟩
    refine (p.upper_by_slope (d:=D) hs ?_).trans (add_le_add (h y).1 ?_)
    · intro t ht
      exact p.slope_bound isOpen_univ ((species_ae (q t ht) y.1).mono
        (fun _ v _ => v.1)) (mem_univ y.2)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hs.2 pd
  intro s hs y hy
  have g : value p.profile s y ≤ value p.profile 0 y + 0 * s := by
    apply p.upper_by_slope hs
    intro t ht
    exact p.slope_bound isClosed_closedBall.isOpen_compl ((species_ae (q t ht) y.1).mono
      (fun _ v => v.2)) (show y.2 ∈ (closedBall (0:Space) R)ᶜ from hy)
  rw [(h y).2 hy,zero_mul,zero_add] at g
  exact le_antisymm g (mul_nonneg (density_nonneg z) ((p y.1).nonneg s hs y.2))

end Inventory
end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
