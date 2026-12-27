/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnRetainSpatialLedger
public import PlasmaLean.Design.CircularMovingGraphBurnRetainSpatialReserve

/-! # Spatial transfer to the gain-16 finite-pulse contract -/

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

/-- The thermal floor still has a 0.05 keV margin per design electron on every cut. -/
theorem SpatialErrors.thermal_floor (e : SpatialErrors g a b ρ h) {r t}
    (hr : r ∈ Ioc (0:ℝ) 1) (ht : t ∈ I) :
    38.05*Fusion.keV*g.count r ≤ (h.volume r).energy t := by
  obtain ⟨c,s⟩ := g.weights hr
  refine le_trans ?_ (e.heat r hr t ht)
  simp only [region,Geometry.count]
  linarith only
    [mul_le_mul_of_nonneg_left (a.cell.bounds t ht).storage.le (mul_nonneg joule.le c.1),
    mul_le_mul_of_nonneg_left (b.cell.bounds t ht).storage.le (mul_nonneg joule.le s.1)]

/-- All three inventories retain a margin on every positive cut. -/
theorem SpatialErrors.particle_floor (e : SpatialErrors g a b ρ h) {r t}
    (hr : r ∈ Ioc (0:ℝ) 1) (ht : t ∈ I) (i : PulseSpecies) :
    (charge i + 0.00025)*g.count r ≤ ((h.volume r).species i).inventory t := by
  obtain ⟨c,s⟩ := g.weights hr
  refine le_trans ?_ (e.particles r hr t ht i)
  simp only [species,Geometry.count]
  linarith only [mul_le_mul_of_nonneg_left (a.number_margin ht i).le c.1,
    mul_le_mul_of_nonneg_left (b.number_margin ht i).le s.1]

/-- The signed balances and profile floors imply the exact residual transport budgets. -/
theorem SpatialErrors.transport (e : SpatialErrors g a b ρ h) (l : SpatialLedger g ρ h) :
    FinitePulseTransport (spatialTarget g) h := by
  refine .of_profile_floors l.heat l.particles ?_ ?_
  · intro r hr t ht
    have p := (design_count_pos g hr).le
    change ((38*Fusion.keV*g.count r).toNNReal : ℝ) ≤ _
    rw [Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (by norm_num) joule.le) p)]
    linarith only [e.thermal_floor hr ht,mul_nonneg joule.le p]
  · intro r hr t ht i
    have p := (design_count_pos g hr).le
    have pi : 0 ≤ charge i := by cases i <;> norm_num [charge]
    change ((charge i*g.count r).toNNReal : ℝ) ≤ _
    rw [Real.coe_toNNReal _ (mul_nonneg pi p)]
    linarith only [e.particle_floor hr ht i,p]

/-- Actual density and temperature margins include the observation at label zero. -/
theorem SpatialErrors.core_floor (e : SpatialErrors g a b ρ h) {r t}
    (hr : r ∈ Icc (0:ℝ) (g.θ/2)) (ht : t ∈ I) (i : PulseSpecies) :
    (floorDensity i).val + 2*10^17 < ((h.volume r).species i).density t ∧
    10.05 < ((h.volume r).species i).temperature t := by
  have inside : r ≤ g.θ := by linarith [hr.2,g.inner]
  constructor
  · refine lt_of_lt_of_le ?_ (e.density r hr t ht i)
    have u := a.number_margin ht i
    simp only [species,ite_eq_left inside]
    cases i <;> norm_num [floorDensity,charge] at u ⊢ <;> linarith
  · refine lt_of_lt_of_le ?_ (e.core r hr t ht i)
    simp only [species,ite_eq_left inside]
    linarith [(a.temperature_margin ht i).1]

/-- The outer diagnostic has a 0.3 keV margin below the edge ceiling. -/
theorem SpatialErrors.edge_ceiling (e : SpatialErrors g a b ρ h) {t}
    (ht : t ∈ I) (i : PulseSpecies) : ((h.volume 1).species i).temperature t < 21.7 := by
  refine lt_of_le_of_lt (e.edge t ht i) ?_
  simp only [species,ite_eq_right (not_le.mpr g.outer)]
  linarith [(b.temperature_margin ht i).2]

/-- All instantaneous limits and the deposited energy cap hold on this history. -/
theorem SpatialErrors.limits (e : SpatialErrors g a b ρ h) (l : SpatialLedger g ρ h) :
    PulseOperatingLimits (spatialTarget g) h := by
  constructor
  · intro r hr t ht i
    obtain ⟨d,u⟩ := e.core_floor hr ht i
    change (floorDensity i).val ≤ _ ∧ (10:ℝ) ≤ _
    constructor <;> linarith
  · intro t ht i
    change _ ≤ (22:ℝ)
    linarith only [e.edge_ceiling ht i]
  · intro t ht
    rw [l.auxiliary 1 full_cut t ht]
    exact ⟨le_rfl,le_rfl⟩
  · intro t ht i
    rw [l.fueling 1 full_cut t ht i]
    exact ⟨le_rfl,le_rfl⟩
  · obtain ⟨p,safe,u,v,_⟩ := l.plant
    intro t ht
    rw [u,v]
    simpa only [spatialTarget,target,spec,NNReal.coe_ofNat] using safe t ht
  · intro r hr t ht
    refine ⟨?_,l.alpha.bound hr ht,(l.radiation.bound hr ht).1,l.fusion.bound hr ht,?_⟩
    · rw [l.auxiliary r hr t ht,l.auxiliary 1 full_cut t ht]
      exact ⟨le_rfl,le_rfl⟩
    · intro i
      rw [l.fueling r hr t ht i,l.fueling 1 full_cut t ht i]
      exact ⟨le_rfl,le_rfl⟩
  · intro t ht
    change _ ≤ (0:ℝ) + _
    rw [zero_add]
    apply le_of_sub_nonneg
    refine le_trans ?_ (e.reserve ht)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) joule.le)
      (design_count_pos g e.cut).le) ht.1

/-- The actual denominator is positive. Retaining all helium still allows a gain
strictly greater than 16.33 when the comparison tolerances are met. -/
theorem SpatialErrors.absorbed_gain (e : SpatialErrors g a b ρ h) (l : SpatialLedger g ρ h) :
    0 < (h.startupAbsorbed : ℝ) + (h.volume 1).aux.total 10 ∧
    16.33 < h.fusion.total 10 / ((h.startupAbsorbed : ℝ) + (h.volume 1).aux.total 10) := by
  have ht : (10:ℝ) ∈ I := right_mem_Icc.mpr (by norm_num)
  rw [zero_prefix (l.auxiliary 1 full_cut) ht,l.preparation,add_zero]
  have p := mul_pos joule (design_count_pos g e.cut)
  have d : 0 < 50*Fusion.keV*g.count ρ := by linarith only [p]
  exact ⟨d,(lt_div_iff₀ d).mpr (by linarith only [p,e.yield])⟩

/-- Conditional spatial performance on the supplied histories. The kinetic estimates,
the identification of the observation map and the plant hypothesis are external. -/
theorem spatial_transfer (l : SpatialLedger g ρ h) (e : SpatialErrors g a b ρ h) :
    FinitePulsePerformance (spatialTarget g) h := by
  have ht : (10:ℝ) ∈ I := right_mem_Icc.mpr (by norm_num)
  have aux := zero_prefix (l.auxiliary 1 full_cut) ht
  obtain ⟨p,u⟩ := e.absorbed_gain l
  refine ⟨⟨e.transport l,e.limits l⟩,h.startupAbsorbed.val_nonneg,aux.ge,p,?_⟩
  change 16*((h.startupAbsorbed : ℝ) + (h.volume 1).aux.total 10) ≤ h.fusion.total 10
  linarith only [p,(lt_div_iff₀ p).mp u]

/-- The calibrated cells can be fixed as the geometry, collar and history vary. -/
theorem spatial_family {ι : Type*} {f : Filter ι} (G : ι → Geometry) (R : ι → ℝ)
    (H : ι → PulseHistory 10) (l : ∀ᶠ i in f, SpatialLedger (G i) (R i) (H i))
    (e : ∀ᶠ i in f, SpatialErrors (G i) a b (R i) (H i)) :
    ∀ᶠ i in f, FinitePulsePerformance (spatialTarget (G i)) (H i) := by
  filter_upwards [l,e] with i u v using spatial_transfer u v

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain
