/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnRetainSpatialTransfer

/-! # Consistency and rejection tests for the gain-16 transfer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain

open MeasureTheory Set Fields Filter
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Bosch PlasmaLean.Contract
open Operating hiding Layer I species history region limits performance local_profile transport
  SpatialErrors SpatialLedger spatial_transfer spatial_family
open scoped NNReal

variable {T : ℝ} {hT : T ∈ Icc 15 15.01} {a : Layer T hT 0.01}
    {b : Layer T hT 0.009} {g : Geometry} {h : PulseHistory 10} {ρ : ℝ}

/-- A nonnegative pair of cell powers increases with the measured cut. -/
theorem NestedRate.power_pair (g : Geometry) {A B : PulseRate 10}
    (ha : ∀ t ∈ I, 0 ≤ A.rate t) (hb : ∀ t ∈ I, 0 ≤ B.rate t) :
    NestedRate (fun r t => (power g r A B).rate t) := by
  refine ⟨fun _ hr _ ht => (power_mono g hr (ha _ ht) (hb _ ht)).1,?_⟩
  intro t ht r _ u _ le
  have p := g.pos
  have c : g.core r ≤ g.core u :=
    mul_le_mul_of_nonneg_left (min_le_min_right _ le) (by positivity)
  have s : g.shell r ≤ g.shell u :=
    mul_le_mul_of_nonneg_left (max_le_max_right _ (sub_le_sub_right le _)) (by positivity)
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c joule.le) (ha t ht))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s joule.le) (hb t ht))

/-- The autonomous retained cells provide nonnegative source rates. -/
private theorem active_rates {q t : ℝ} (l : Layer T hT q) (ht : t ∈ I) :
    0 ≤ l.dep.rate t ∧ 0 ≤ l.rad.rate t ∧ 0 ≤ l.release.rate t := by
  have m := l.cell.bounds t ht
  refine ⟨?_,m.radiation.1,?_⟩
  · change 0 ≤ 4*(l.x t).WF
    linarith [m.fast.1,m.alpha.1]
  · change 0 ≤ 17589*(l.x t).R
    linarith [m.rate.1]

/-- At zero collar width the two nontrivial cells meet every accounting premise. -/
theorem reference_ledger (g : Geometry) (p : Plant) (a : Layer T hT 0.01)
    (b : Layer T hT 0.009) (safe : p.Safe) : SpatialLedger g 1 (history g p a b) := by
  have e : ∀ i, (species g a b 1 i).inventory 0 = launchShare i * g.count 1 := by
    intro i
    cases i <;>
      simp only [species,Layer.count,Stock.fuel,a.cell.initial.1,b.cell.initial.1,
        launchShare,Geometry.count] <;> ring
  refine ⟨⟨fun r _ _ ht => heat g a b r ht,fun r _ _ ht => particles g a b r ht⟩,
    NestedRate.power_pair g (fun _ ht => (active_rates a ht).1)
      (fun _ ht => (active_rates b ht).1),
    NestedRate.power_pair g (fun _ ht => (active_rates a ht).2.1)
      (fun _ ht => (active_rates b ht).2.1),
    NestedRate.power_pair g (fun _ ht => (active_rates a ht).2.2)
      (fun _ ht => (active_rates b ht).2.2),
    fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,?_,e,?_,
    ⟨p,safe,rfl,rfl,rfl,rfl⟩⟩
  · intro t _ i
    change (0:ℝ) + 0 = 0
    exact add_zero 0
  · change 50*Fusion.keV*g.count 1 = 50*Fusion.keV*(species g a b 1 .electron).inventory 0
    rw [e,launchShare,one_mul]

/-- The reference itself meets the one-sided tolerances with no missing collar. -/
theorem reference_errors (g : Geometry) (p : Plant) (a : Layer T hT 0.01)
    (b : Layer T hT 0.009) : SpatialErrors g a b 1 (history g p a b) := by
  have j := joule
  have k := g.count_pos
  refine ⟨right_mem_Ioc.mpr g.outer,?_,?_,?_,?_,?_,?_,?_⟩
  · intro r hr t _
    have m := design_count_pos g hr
    exact sub_le_self _ (by positivity)
  · intro r hr t _ i
    have m := design_count_pos g hr
    exact sub_le_self _ (by positivity)
  · exact fun _ _ _ _ _ => sub_le_self _ (by norm_num)
  · exact fun _ _ _ _ _ => sub_le_self _ (by norm_num)
  · exact fun _ _ _ => le_add_of_nonneg_right (by norm_num)
  · exact fun _ _ => sub_le_self _ (by positivity)
  · exact fun _ _ => le_add_of_nonneg_right (by positivity)

/-- Fully checked comparison witness and gain using these same hypotheses.
This tests the algebra at zero collar width and makes no kinetic existence claim. -/
theorem reference_transfer (g : Geometry) (p : Plant) (a : Layer T hT 0.01)
    (b : Layer T hT 0.009) (safe : p.Safe) :
    FinitePulsePerformance (spatialTarget g) (history g p a b) :=
  spatial_transfer (reference_ledger g p a b safe) (reference_errors g p a b)

/-- A device with no fusion cannot satisfy the comparison, even with arbitrary balances. -/
theorem reject_zero_release (z : h.fusion.total 10 = 0) :
    ¬SpatialErrors g a b ρ h := fun e => e.release_pos.ne' z

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain
