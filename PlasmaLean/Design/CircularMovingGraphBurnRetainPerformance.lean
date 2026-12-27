/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnRetainHistory

/-! # Two layers at absorbed gain 16.34 -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain
open MeasureTheory Set Fields
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Bosch

open PlasmaLean.Contract
open Operating hiding Layer I species history region limits performance local_profile transport
open scoped NNReal
variable {T : ℝ} {hT : T ∈ Icc 15 15.01}
  (g : Geometry) (p : Plant) (a : Layer T hT 0.01) (b : Layer T hT 0.009)

private theorem input_pos {q t : ℝ} (l : Layer T hT q) (ht : t ∈ I) :
    0 ≤ l.dep.rate t ∧ 0 ≤ l.rad.rate t ∧ 0 ≤ l.release.rate t := by
  have m := l.cell.bounds t ht
  refine ⟨?_,m.radiation.1,?_⟩
  · change 0 ≤ 4*(l.x t).WF
    linarith [m.fast.1,m.alpha.1]
  · change 0 ≤ 17589*(l.x t).R
    linarith [m.rate.1]

theorem limits (safe : p.Safe) : PulseOperatingLimits (target g) (history g p a b) := by
  obtain ⟨c,s⟩ := g.weights (right_mem_Ioc.mpr one_pos)
  have cc := mul_nonneg joule.le c.1
  have ss := mul_nonneg joule.le s.1
  constructor
  · intro r _ t ht i
    have m := local_profile g a b r ht i
    exact ⟨m.1,m.2.1⟩
  · intro t ht i
    exact (local_profile g a b 1 ht i).2.2
  · exact fun _ _ => ⟨le_rfl,le_rfl⟩
  · exact fun _ _ _ => ⟨le_rfl,le_rfl⟩
  · intro t ht
    simpa only [target,spec, history, NNReal.coe_ofNat] using safe t ht
  · intro r hr t ht
    obtain ⟨u,v,w⟩ := input_pos a ht
    obtain ⟨f,j,k⟩ := input_pos b ht
    exact ⟨⟨le_rfl,le_rfl⟩,power_mono g hr u f,(power_mono g hr v j).1,
      power_mono g hr w k,fun _ => ⟨le_rfl,le_rfl⟩⟩
  · intro t ht
    change (power g 1 a.dep b.dep).total t ≤ ((0:ℝ≥0):ℝ) +
      Fusion.alphaEnergy / Fusion.fusionEnergy * (power g 1 a.release b.release).total t
    have ra : Fusion.alphaEnergy / Fusion.fusionEnergy = (3500:ℝ)/17589 := by
      norm_num [Fusion.alphaEnergy,Fusion.fusionEnergy,Fusion.keV]
    have up {q} (l : Layer T hT q) : l.dep.total t ≤ 3500*(l.x t).b := by
      change (∫ s in (0:ℝ)..t, 4*(l.x s).WF) ≤ _
      linarith only [l.cell.available t ht,ht.1]
    rw [power, power, pair_total _ _ _ _ ht, pair_total _ _ _ _ ht, a.fusion_total ht,
      b.fusion_total ht, ra, NNReal.coe_zero]
    linarith only [mul_le_mul_of_nonneg_left (up a) cc,mul_le_mul_of_nonneg_left (up b) ss]

theorem performance (safe : p.Safe) : FinitePulsePerformance (target g) (history g p a b) := by
  have j := joule
  have pos := g.count_pos
  obtain ⟨c,s⟩ := g.weights (right_mem_Ioc.mpr one_pos)
  have cc := mul_nonneg joule.le c.1
  have ss := mul_nonneg joule.le s.1
  have ht : (10:ℝ) ∈ I := right_mem_Icc.mpr (by norm_num)
  have st : 0 < 50*Fusion.keV*g.count 1 := by positivity
  have aux : ((PulseRate.const 10 0).total 10) = 0 := by simp
  refine ⟨⟨transport g p a b,limits g p a b safe⟩,st.le,aux.ge,add_pos_of_pos_of_nonneg st aux.ge,?_⟩
  change 16.34*(50*Fusion.keV*g.count 1 + (PulseRate.const 10 0).total 10) ≤
    (power g 1 a.release b.release).total 10
  rw [aux,power,pair_total _ _ _ _ ht,a.fusion_total ht,b.fusion_total ht,Geometry.count]
  linarith only [cc,ss,mul_le_mul_of_nonneg_left a.cell.burn.le cc,
    mul_le_mul_of_nonneg_left b.cell.burn.le ss]


/-- Both autonomous layers use identical launch temperature and electron
shapes. This concerns homogeneous reference cells with supplied cooling and
external plant limits. It makes no electrical-export claim. -/
theorem homogeneous_retained :
    ∃ T, ∃ hT : T ∈ Icc (15:ℝ) 15.01,
      ∃ a : Layer T hT 0.01, ∃ b : Layer T hT 0.009,
      ∃ i ∈ Ioo (0:ℝ) 1, ∃ j ∈ Ioo (0:ℝ) 1, ∃ r ∈ Ioo (0:ℝ) 1,
        let E := energyAt electron
        let M := Plasma.density electron i
        let H := Plasma.density electron j
        let C := Plasma.density electron r
        Electron.Profile volume E M 22.5 ∧ Electron.Profile volume E H 40 ∧
        Electron.Profile volume E C 10 ∧
        (∃ w g, Realizes volume E M H C a.x w g) ∧
        (∃ w g, Realizes volume E M H C b.x w g) ∧
        ∀ (g : Geometry) (p : Plant), p.Safe →
          FinitePulsePerformance (target g) (history g p a b) := by
  obtain ⟨θ,he,w⟩ := nominal_pulse
  obtain ⟨u,v,x,c⟩ := w 0.01 (by norm_num)
  obtain ⟨j,k,y,d⟩ := w 0.009 (by norm_num)
  have pe : 0 < electron := by norm_num [electron]
  obtain ⟨i,pi,init⟩ := Plasma.calibrate pe (m := 22.5) (by constructor <;> norm_num)
  obtain ⟨h,ph,hot⟩ := Plasma.calibrate pe (m := 40) (by constructor <;> norm_num)
  obtain ⟨l,pl,cold⟩ := Plasma.calibrate pe (m := 10) (by constructor <;> norm_num)
  let a : Layer θ he 0.01 := ⟨u,v,x,c⟩
  let b : Layer θ he 0.009 := ⟨j,k,y,d⟩
  exact ⟨θ,he,a,b,i,pi,h,ph,l,pl,init,hot,cold,c.electrons init hot cold,
    d.electrons init hot cold,fun g p => performance g p a b⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain
