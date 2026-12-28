/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakDisplacement

/-! # Comparing kinetic moments at two displaced field sensors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Timelike

open Tail

variable {m q : Fin 6 → ℝ} {b : Symbol} {c : Profile}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field} {T t s A C L S X U J : ℝ}
    {K : Space → ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u : History T}
    {F : Space × ℝ → ℝ} {f : ℝ → Total} {g : Total} {y : Space}
    {rate : Fin 6 → ℝ → ℝ}


theorem Control.moments (m : Control F X)
    (h : Compared A D H y s g (fun x => F (x,s)))
    (box : Box C g) (off : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → g z = 0)
    (ck : Integrable K) (a : Space) (p : 0 ≤ J) (q : 0 ≤ U)
    {ψ φ : Weight}
    (i : Integrable (fun z => g z * eval ψ s z) ν)
    (j : Integrable (fun z => g z * eval φ s z) ν)
    (w : ∀ (x : Space) (z : Species.Momentum), z.2 ∈ closedBall 0 L →
      ‖eval φ s (x+y,z)‖ ≤ |K (x-a)| * J)
    (l : ∀ (x : Space) (z : Species.Momentum), z.2 ∈ closedBall 0 L →
      ‖eval φ s (x+y,z) - eval ψ s (x,z)‖ ≤ |K (x-a)| * (U * fieldShift D H y s x)) :
    |moment φ s g - moment ψ s g| ≤ (J + countCeiling L C * U) * sensor K F a s := by
  have tr := measurePreserving_add_right (volume : Measure Space) y
  have ig := L1.integrable_coeFn g
  have a₀ := m.int ck a s
  rw [← Real.norm_eq_abs,moment,moment,integral_prod _ j,integral_prod _ i,
    ← integral_add_right_eq_self _ y,sensor,← integral_const_mul]
  have ij := tr.integrable_comp_of_integrable j.integral_prod_left
  erw [← integral_sub ij i.integral_prod_left]
  apply norm_integral_le_of_norm_le (a₀.const_mul _)
  have o := Measure.ae_ae_of_ae_prod off
  filter_upwards [o,tr.quasiMeasurePreserving.ae o,Measure.ae_ae_of_ae_prod box,
    ig.prod_right_ae,tr.quasiMeasurePreserving.ae ig.prod_right_ae,i.prod_right_ae,
    tr.quasiMeasurePreserving.ae j.prod_right_ae,h.phase,h.field]
    with x ox oy b ix iy ix' iy' r hs
  have v := paired (g:=fun z => g (x,z)) (g':=fun z => g (x+y,z))
    (a:=fun z => eval ψ s (x,z)) (a':=fun z => eval φ s (x+y,z))
    ix iy ix' iy' ox oy (w x) (l x)
  refine v.trans ?_
  have np : 0 ≤ fieldShift D H y s x := by unfold fieldShift; positivity
  have fg := count_bound b ox
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right r (mul_nonneg (abs_nonneg _) p))
    (mul_le_mul fg (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs q) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (mul_nonneg q np)) (count_nonneg _ _))) ?_
  exact le_of_eq (by ring)

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
