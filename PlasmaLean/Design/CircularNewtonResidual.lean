/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularNewtonDomain

/-! # Passage to the limit in the two label equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace Orbit
variable {d : Budget} {H V : Ham} {m M ω : ℝ} {U : Domain H V m M}
  {b : ℕ → ℝ} (o : Orbit d U ω b)

theorem residual {X W : Label} (cx : Converges o.X X) (cw : Converges o.W W)
    (small : ∀ z, ‖fderiv ℝ X z - ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1/2)
    (z : ℝ × ℝ) :
    state X W z ∈ U.S ∧ energyError H X W z = 0 ∧ flowError V ω X W z = 0 := by
  have ne : fderiv ℝ X z (1,0) ≠ 0 := by
    have h := ContinuousLinearMap.le_of_opNorm_le _ (small z) (1,0)
    simp [Prod.norm_def, Real.norm_eq_abs, abs_le] at h
    linarith
  have mom := (cw.slope z (1,0)).div (cx.slope z (1,0)) ne
  have lim : Tendsto (fun n => state (o.X n) (o.W n) z) atTop (𝓝 (state X W z)) :=
    ((cx.point z).prodMk_nhds tendsto_const_nhds).prodMk_nhds mom
  have mem : ∀ᶠ n in atTop, state (o.X n) (o.W n) z ∈ U.S := Eventually.of_forall fun n => o.inside n z
  have hz := U.closed.mem_of_tendsto lim mem
  have loc := tendsto_nhdsWithin_iff.mpr ⟨lim,mem⟩
  have hv := (U.velocity _ hz).tendsto.comp loc
  have he := (U.energy _ hz).tendsto.comp loc
  refine ⟨hz,?_,?_⟩
  · exact d.exact_zero (((cw.slope z (0,1)).sub (mom.mul (cx.slope z (0,1)))).add he)
      (fun n => o.E n z)
  · exact d.exact_zero (hv.sub ((cx.slope z (0,1)).add
      (tendsto_const_nhds.mul (cx.slope z (1,0))))) (fun n => o.R n z)

end Orbit

end PlasmaLean.Circular.CoilControl.Newton
