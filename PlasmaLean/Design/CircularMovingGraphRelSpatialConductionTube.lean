/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionHigh
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionRelative

/-! # Scaled collar bounds with physical constants fixed before amplitude -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

open scoped NNReal
open Flights GraphMetric.Dilation

variable {R z : ℝ → ℝ → ℝ} {K₀ : ℝ≥0} {t L r : ℝ}

def cost (K : ℝ≥0) := (2*π+1)^2 * ((K:ℝ)+2)^3 * (π*4/3)

theorem cost_pos (K : ℝ≥0) : 0 < cost K := by unfold cost; positivity

theorem Covered.layer (e : EmbeddedTorus R z) (h : Covered K₀ (range (torusMap R z)))
    (ht : t ∈ Ioc (0:ℝ) 1) :
    volume (thickening t (frontier (core R z))) ≤ ENNReal.ofReal (cost K₀*t) := by
  obtain ⟨F,lip,eq⟩ := h
  have sub := component_frontier e.periodicTorus.isCompact_range_torusMap.isClosed (Axis.circle 0)
  change frontier (core R z) ⊆ range (torusMap R z) at sub
  rw [eq] at sub
  have pt := ht.1
  obtain ⟨N,c,card,cov⟩ := layer_grid two_pi_pos lip pt ht.2
  let r := t + ((K₀:ℝ)+1)*t
  have pos : 0 < r := by unfold r; positivity
  have s : thickening t (frontier (core R z)) ⊆ ⋃ j, ball (c j) r := by
    intro x hx
    obtain ⟨y,hy,dy⟩ := mem_thickening_iff.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (cov (sub hy))
    exact mem_iUnion.mpr ⟨j,mem_ball.mpr ((dist_triangle _ y _).trans_lt
      (add_lt_add dy (mem_ball.mp hj)))⟩
  apply (measure_mono s).trans
  apply (measure_iUnion_le _).trans
  simp only [EuclideanSpace.volume_ball_fin_three,tsum_fintype,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← ENNReal.ofReal_pow pos.le,← ENNReal.ofReal_mul (by positivity : 0 ≤ r^3),
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((2*π+1)^2/t^2) * (r^3 * (π*4/3)) := by gcongr
    _ = cost K₀*t := by unfold cost r; field_simp; ring

theorem Covered.scaled (e : EmbeddedTorus R z) (h : Covered K₀ (range (torusMap R z)))
    (pr : 0 < r) (hl : 2*r ≤ L) :
    volume.real (cthickening r (frontier (Dilation.back L ⁻¹' core R z))) ≤
      cost K₀ * (2*r) * L^2 := by
  have pl : 0 < L := by linarith
  have pt : 0 < 2*r/L := by positivity
  have eq := thickening_scale pl (frontier (core R z)) (2*r/L)
  rw [mul_div_cancel₀ _ pl.ne'] at eq
  have sub := cthickening_subset_thickening' (by positivity) (by linarith : r < 2*r)
    (frontier (Dilation.back L ⁻¹' core R z))
  rw [frontier_scale pl,eq] at sub
  rw [frontier_scale pl]
  have bound := h.layer e (t := 2*r/L) ⟨pt,(div_le_one pl).mpr hl⟩
  have bd : Bornology.IsBounded (frontier (core R z)) :=
    e.periodicTorus.isCompact_range_torusMap.isBounded.subset
      (component_frontier e.periodicTorus.isCompact_range_torusMap.isClosed _)
  have finite := bd.thickening (δ := 2*r/L)
  have sc := (finite.isCompact_closure.image
    (by fun_prop : Continuous (fun x : Space => L • x))).isBounded.subset (image_mono subset_closure)
  rw [scaled_region pl] at sc
  refine (measureReal_mono sub sc.measure_lt_top.ne).trans ?_
  have lt := ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
  rw [ENNReal.toReal_ofReal (mul_pos (cost_pos _) pt).le] at lt
  rw [volume_scale pl isOpen_thickening.measurableSet]
  refine (mul_le_mul_of_nonneg_left lt (pow_nonneg pl.le 3)).trans_eq ?_
  field_simp

def twoFaceCost (K : ℝ≥0) :=
  cost (2*K)*(2*(SI.light*13)) + cost (2*(2*K))*(2*(SI.light*13))

theorem twoFaceCost_pos (K : ℝ≥0) : 0 < twoFaceCost K := by
  have p := light_pos
  have a := cost_pos (2*K)
  have b := cost_pos (2*(2*K))
  unfold twoFaceCost
  positivity

/-- This quadratic collar bound holds on every selected device, even
when the return surface and magnetic amplitude are not fixed. -/
theorem Shape.collar {ρ Λ : ℝ} (sh : Shape K₀ ρ v H) (hl : 26 ≤ Λ) :
    CollarBound v (twoFaceCost K₀) Λ := by
  have p : 0 < SI.light * 13 := mul_pos light_pos (by norm_num)
  have b : 2*(SI.light*13) ≤ SI.light*Λ :=
    (show 2*(SI.light*13) = SI.light*26 by ring).le.trans
      (mul_le_mul_of_nonneg_left hl light_pos.le)
  unfold CollarBound MeteredRun.collar twoFaceCost
  rw [cthickening_union,add_mul]
  exact (measureReal_union_le _ _).trans (add_le_add
    (sh.1.scaled v.dom.inner p b) (sh.2.1.scaled v.dom.outer p b))

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
