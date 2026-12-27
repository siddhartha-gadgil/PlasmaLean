/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnSpatial

/-! # Transfer of the fixed specification to signed spatial histories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn.Operating

open MeasureTheory Set Bath.Burn PlasmaLean.Contract
open scoped NNReal

variable {a b : Layer} {g : Geometry} {h : PulseHistory 10}

private theorem unit_radius : (1:ℝ) ∈ Ioc (0:ℝ) 1 := right_mem_Ioc.mpr one_pos

theorem SpatialLedger.deposit (l : SpatialLedger g h) {t} (ht : t ∈ I) :
    (h.volume 1).alphaDep.total t ≤ Fusion.alphaEnergy / Fusion.fusionEnergy *
      h.fusion.total t := by
  obtain ⟨N,J,X,n,j,x,e,b⟩ := l.fast t ht
  have ra : Fusion.alphaEnergy / Fusion.fusionEnergy = (3500:ℝ)/17589 := by
    norm_num [Fusion.alphaEnergy,Fusion.fusionEnergy,Fusion.keV]
  rw [ra,e,Fusion.fusionEnergy]
  linarith only [b,mul_nonneg joule.le n,mul_nonneg joule.le j,mul_nonneg joule.le x]

theorem SpatialErrors.aux (err : SpatialErrors g a b h) (l : SpatialLedger g h)
    {t} (ht : t ∈ I) :
    (h.volume 1).aux.rate t ∈ Icc 0 (0.51*Fusion.keV*g.count 1) := by
  obtain ⟨c,s⟩ := g.weights unit_radius
  have cc := mul_nonneg joule.le c.1
  have ss := mul_nonneg joule.le s.1
  refine ⟨(l.auxiliary.bound unit_radius ht).1,(err.power t ht).trans ?_⟩
  change Fusion.keV*g.core 1*a.aux.rate t + Fusion.keV*g.shell 1*b.aux.rate t +
    0.01*Fusion.keV*g.count 1 ≤ _
  unfold Geometry.count
  linarith only [mul_le_mul_of_nonneg_left (aux_bounds a ht).2 cc,
    mul_le_mul_of_nonneg_left (aux_bounds b ht).2 ss]

theorem SpatialErrors.limits (err : SpatialErrors g a b h) (l : SpatialLedger g h)
    (ha : Nominal 0.01 a) (hb : Nominal 0.009 b) :
    PulseOperatingLimits (spec g) h := by
  constructor
  · intro r hr t ht i
    have inside : r ≤ g.θ := by
      change r ∈ Icc (0:ℝ) (g.θ/2) at hr
      linarith [hr.2,g.inner]
    constructor
    · refine le_trans ?_ (err.density r hr t ht i)
      have u := count_bound a ht i
      change (floorDensity i).val ≤ _
      simp only [species,ite_eq_left inside]
      cases i <;> norm_num [floorDensity,charge] at u ⊢ <;> linarith
    · refine le_trans ?_ (err.core r hr t ht i)
      change (10:ℝ) ≤ _
      simp only [species,ite_eq_left inside]
      linarith [(ha.margin ht i).1]
  · intro t ht i
    refine (err.edge t ht i).trans ?_
    change _ ≤ (22:ℝ)
    simp only [species,ite_eq_right (not_le.mpr g.outer)]
    linarith [(hb.margin ht i).2]
  · intro t ht
    exact ⟨(err.aux l ht).1,(err.aux l ht).2.trans (Real.le_coe_toNNReal _)⟩
  · intro t ht i
    rw [l.fueling 1 unit_radius t ht i]
    exact ⟨le_rfl,le_rfl⟩
  · obtain ⟨p,safe,e,f,_⟩ := l.plant
    intro t ht
    rw [e,f]
    simpa only [spec,NNReal.coe_ofNat] using safe t ht
  · intro r hr t ht
    refine ⟨l.auxiliary.bound hr ht,l.alpha.bound hr ht,(l.radiation.bound hr ht).1,
      l.fusion.bound hr ht,?_⟩
    intro i
    rw [l.fueling r hr t ht i,l.fueling 1 unit_radius t ht i]
    exact ⟨le_rfl,le_rfl⟩
  · intro t ht
    simpa only [spec,NNReal.coe_zero,zero_add] using l.deposit ht


theorem SpatialErrors.yield (err : SpatialErrors g a b h) :
    716.5*Fusion.keV*g.count 1 ≤ h.fusion.total 10 := by
  obtain ⟨c,s⟩ := g.weights unit_radius
  have cc := mul_nonneg joule.le c.1
  have ss := mul_nonneg joule.le s.1
  have ht : (10:ℝ) ∈ I := right_mem_Icc.mpr (by norm_num)
  refine le_trans ?_ err.nuclear
  change _ ≤ (Operating.power g 1 a.release b.release).total 10 - _
  rw [Operating.power,pair_total _ _ _ _ ht,a.fusion_total ht,b.fusion_total ht,Geometry.count]
  linarith only [cc,ss,mul_le_mul_of_nonneg_left a.burn.le cc,
    mul_le_mul_of_nonneg_left b.burn.le ss]

/-- Conditional performance with the actual diagnostics and all prefix
balances. No sign assumption is placed on heat or particle transport.
No electrical output is credited. -/
theorem spatial_transfer (ha : Nominal 0.01 a) (hb : Nominal 0.009 b)
    (ledger : SpatialLedger g h) (err : SpatialErrors g a b h) :
    FinitePulsePerformance (spec g) h := by
  have ht : (10:ℝ) ∈ I := right_mem_Icc.mpr (by norm_num)
  have p := (PulseRate.const 10 0).total_mono (h.volume 1).aux
    (fun _ hs => (err.aux ledger hs).1) ht
  have u := (h.volume 1).aux.total_mono (.const 10 (0.51*Fusion.keV*g.count 1))
    (fun _ hs => (err.aux ledger hs).2) ht
  rw [PulseRate.total_const,mul_zero] at p
  rw [PulseRate.total_const] at u
  obtain ⟨n,hn,e⟩ := ledger.startup
  have st : 0 < (h.startupAbsorbed : ℝ) := by
    rw [e]
    exact mul_pos (mul_pos (by norm_num) joule) hn.1
  refine ⟨⟨err.transport ledger,err.limits ledger ha hb⟩,st.le,p,add_pos_of_pos_of_nonneg st p,?_⟩
  change 13*((h.startupAbsorbed : ℝ) + (h.volume 1).aux.total 10) ≤ h.fusion.total 10
  rw [e]
  linarith only [u,err.yield,mul_nonneg joule.le g.count_pos.le,
    mul_le_mul_of_nonneg_left hn.2 joule.le]

/-- The same two calibrated cells certify any family of geometries for
which the all-time errors and ledger are eventually controlled. -/
theorem spatial_family {ι : Type*} {f : Filter ι} (G : ι → Geometry) (H : ι → PulseHistory 10)
    (ha : Nominal 0.01 a) (hb : Nominal 0.009 b)
    (ledger : ∀ᶠ i in f, SpatialLedger (G i) (H i))
    (err : ∀ᶠ i in f, SpatialErrors (G i) a b (H i)) :
    ∀ᶠ i in f, FinitePulsePerformance (spec (G i)) (H i) := by
  filter_upwards [ledger,err] with i l e using spatial_transfer ha hb l e

end PlasmaLean.Circular.Construction.Flow.Persist.Burn.Operating
