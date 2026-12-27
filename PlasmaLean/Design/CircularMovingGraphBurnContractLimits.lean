/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnContractHistory

/-! # Operating limits for a homogeneous core and pressure shell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn.Operating

open MeasureTheory Set Bath.Burn PlasmaLean.Contract
open scoped NNReal

variable (g : Geometry) (p : Plant) (a b : Layer)

private theorem release_pos {t} (ht : t ∈ I) : 0 ≤ a.release.rate t := by
  change 0 ≤ 17589*(a.x t).R
  linarith [(a.pulse.bounds t ht).rate.1]

private theorem rad_pos {t} (ht : t ∈ I) : 0 ≤ a.rad.rate t := by
  change 0 ≤ (a.x t).B
  linarith [(a.pulse.bounds t ht).radiation.1]

theorem limits (safe : p.Safe) : PulseOperatingLimits (spec g) (history g p a b) := by
  obtain ⟨c,s⟩ := g.weights (right_mem_Ioc.mpr one_pos)
  have cc := mul_nonneg joule.le c.1
  have ss := mul_nonneg joule.le s.1
  constructor
  · intro r _ t ht i
    have m := local_profile g a b r ht i
    exact ⟨m.1,m.2.1⟩
  · intro t ht i
    exact (local_profile g a b 1 ht i).2.2
  · intro t ht
    have u := aux_bounds a ht
    have w := aux_bounds b ht
    refine ⟨(power_mono g (A:=a.aux) (B:=b.aux) (right_mem_Ioc.mpr one_pos) (t:=t)
      u.1 w.1).1, ?_⟩
    change Fusion.keV*g.core 1*a.aux.rate t + Fusion.keV*g.shell 1*b.aux.rate t ≤
      ((0.51*Fusion.keV*g.count 1).toNNReal : ℝ)
    refine le_trans ?_ (Real.le_coe_toNNReal _)
    unfold Geometry.count
    linarith only [mul_le_mul_of_nonneg_left u.2 cc,mul_le_mul_of_nonneg_left w.2 ss,cc,ss]
  · exact fun _ _ _ => ⟨le_rfl,le_rfl⟩
  · intro t ht
    simpa only [spec, history, NNReal.coe_ofNat] using safe t ht
  · intro r hr t ht
    exact ⟨power_mono g (A:=a.aux) (B:=b.aux) hr (t:=t) (aux_bounds a ht).1 (aux_bounds b ht).1,
      power_mono g hr (dep_pos a ht) (dep_pos b ht),
      (power_mono g hr (rad_pos a ht) (rad_pos b ht)).1,
      power_mono g hr (release_pos a ht) (release_pos b ht),fun _ => ⟨le_rfl,le_rfl⟩⟩
  · intro t ht
    change (power g 1 a.dep b.dep).total t ≤ ((0:ℝ≥0):ℝ) +
      Fusion.alphaEnergy / Fusion.fusionEnergy * (power g 1 a.release b.release).total t
    have ra : Fusion.alphaEnergy / Fusion.fusionEnergy = (3500:ℝ)/17589 := by
      norm_num [Fusion.alphaEnergy,Fusion.fusionEnergy,Fusion.keV]
    have u : a.dep.total t ≤ 3500*(a.x t).b := (a.subpulse ht).availability.2
    have w : b.dep.total t ≤ 3500*(b.x t).b := (b.subpulse ht).availability.2
    rw [power, power, pair_total _ _ _ _ ht, pair_total _ _ _ _ ht, a.fusion_total ht,
      b.fusion_total ht, ra, NNReal.coe_zero]
    linarith only [mul_le_mul_of_nonneg_left u cc,mul_le_mul_of_nonneg_left w ss]

theorem performance (safe : p.Safe) : FinitePulsePerformance (spec g) (history g p a b) := by
  have j := joule
  have pos := g.count_pos
  obtain ⟨c,s⟩ := g.weights (right_mem_Ioc.mpr one_pos)
  have cc := mul_nonneg joule.le c.1
  have ss := mul_nonneg joule.le s.1
  have ht : (10:ℝ) ∈ I := right_mem_Icc.mpr (by norm_num)
  have aux (l : Layer) : l.aux.total 10 ∈ Icc 0 5 := by
    have r := l.pulse.absorbed
    unfold input at r
    change (∫ t in (0:ℝ)..10, (l.x t).H) ∈ Icc 0 5
    constructor <;> linarith [r.1,r.2]
  have u := aux a
  have w := aux b
  have pu : 0 ≤ (power g 1 a.aux b.aux).total 10 := by
    rw [power,pair_total _ _ _ _ ht]
    exact add_nonneg (mul_nonneg cc u.1) (mul_nonneg ss w.1)
  have st : 0 < 50*Fusion.keV*g.count 1 := by positivity
  refine ⟨⟨transport g p a b,limits g p a b safe⟩, st.le, pu, add_pos_of_pos_of_nonneg st pu, ?_⟩
  change 13*(50*Fusion.keV*g.count 1 + (power g 1 a.aux b.aux).total 10) ≤
    (power g 1 a.release b.release).total 10
  rw [power,power,pair_total _ _ _ _ ht,pair_total _ _ _ _ ht,
    a.fusion_total ht,b.fusion_total ht,Geometry.count]
  linarith only [cc,ss,mul_le_mul_of_nonneg_left a.burn.le cc,
    mul_le_mul_of_nonneg_left b.burn.le ss, mul_le_mul_of_nonneg_left u.2 cc,
    mul_le_mul_of_nonneg_left w.2 ss]

end PlasmaLean.Circular.Construction.Flow.Persist.Burn.Operating
