/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSharp

/-! # The launch kinetic bound with the measured electron windows -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Kernel
namespace Matched.Resolved.Setup


theorem upper {m a b l h : ℝ} (hm : 510 ≤ m)
    (lo : KineticProfile m 14 13 a) (hi : KineticProfile m 34 31 b)
    (pl : l ∈ Icc (22.49:ℝ) 22.5) (ph : h ≤ 22.5) :
    h + mix (48-l) a b < 48.84 := by
  have d : 14/(2*m+14) ≤ 34/1054 := by
    rw [div_le_div_iff₀ (by linarith only [hm]) (by norm_num)]
    linarith only [hm]
  have e : 34/(2*m+34) ≤ 34/1054 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hm])
  have p : 0 ≤ 1-(48-l-13)/18 := by linarith only [pl.1]
  have q : 0 ≤ (48-l-13)/18 := by linarith only [pl.2]
  have a' : a ≤ (1+34/1054)*13 :=
    lo.ratio.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl d) (by norm_num))
  have b' : b ≤ (1+34/1054)*31 :=
    hi.ratio.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl e) (by norm_num))
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left a' p,mul_le_mul_of_nonneg_left b' q,pl.1,ph]

/-- The sharper bound uses the actual 14 and 34 keV electron supports. -/
theorem initial {a : Preparation} {c d : ℝ} (z : Zone a c d)
    (h : a.Sharp) : z.thermal 0 < 48.84 := by
  let l : Profile (restEnergy Bosch.electron) 14 := ⟨a.p.low.density,h.1,a.p.low.unit⟩
  let u : Profile (restEnergy Bosch.electron) 34 := ⟨a.p.high.density,h.2,a.p.high.unit⟩
  have m : 0 < restEnergy Bosch.electron := by linarith only [mass_bounds.1]
  have hl : KineticProfile (restEnergy Bosch.electron) 14 13 a.p.low.energy := by
    rw [← a.p.lo]
    exact l.kinetic m
  have hu : KineticProfile (restEnergy Bosch.electron) 34 31 a.p.high.energy := by
    rw [← a.p.hi]
    exact u.kinetic m
  obtain ⟨j,_,f⟩ := launch_bounds a.ht a.fuel
  rw [Zone.thermal,thermalStock,z.s.zb,z.s.zf,z.initial_fuel,Rel.Control.k,z.control.launch]
  simp only [sub_zero,mul_zero,add_zero]
  exact upper mass_bounds.1.le hl hu ⟨j.1.le,j.2⟩ f

end Matched.Resolved.Setup
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
