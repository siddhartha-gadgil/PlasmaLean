/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWeakShape

/-! # Mixed orbit derivatives by second-order differences -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

open scoped ContDiff



section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem second_slope {F : ℝ → E} (c : ContDiff ℝ 2 F) :
    ∃ b : E, Tendsto (fun t : ℝ => t⁻¹ • (t⁻¹ • (F t - F 0) - deriv F 0))
      (𝓝[≠] 0) (𝓝 b) := by
  let b := (2:ℝ)⁻¹ • iteratedDeriv 2 F 0
  have a := (taylor_isLittleO_univ (n := 2) (x₀ := 0) (f := F) (by simpa using c)
    ).tendsto_inv_smul_nhds_zero
  have e (t : ℝ) : taylorWithinEval F 2 univ 0 t =
      F 0 + t • deriv F 0 + t^2 • b := by
    rw [taylorWithinEval_succ,taylorWithinEval_succ]
    norm_num [b,iteratedDerivWithin_univ,iteratedDeriv_one,smul_smul,mul_comm]
  refine ⟨b,?_⟩
  have l := (a.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))).add
    (tendsto_const_nhds (x := b))
  rw [zero_add] at l
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have nz : t ≠ 0 := ht
  simp only [e,sub_zero,smul_sub,smul_add,inv_smul_smul₀ (pow_ne_zero 2 nz)]
  rw [sq,mul_inv,← smul_smul,← smul_smul,← smul_smul,inv_smul_smul₀ nz]
  abel

/-- Recover the mixed derivative from two individual C² orbits and the diagonal
orbit. Strong continuity of the action suffices. -/
theorem mixed_orbit (L : ℝ → E →L[ℝ] E) (z : ∀ x, L 0 x = x)
    (strong : ∀ (G : ℝ → E) (x : E), Tendsto G (𝓝[≠] 0) (𝓝 x) →
      Tendsto (fun t => L t (G t)) (𝓝[≠] 0) (𝓝 x))
    {F : ℝ → E} (c : ContDiff ℝ 2 F)
    (b : ContDiff ℝ 2 (fun t => L t (F 0)))
    (d : ContDiff ℝ 2 (fun t => L t (F t))) :
    DifferentiableAt ℝ (fun t => L t (deriv F 0)) 0 := by
  let H := fun t => L t (F t) - L t (F 0)
  have ch : ContDiff ℝ 2 H := d.sub b
  have dh : deriv H 0 = deriv F 0 := by
    apply HasDerivAt.deriv
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hf := hasDerivAt_iff_tendsto_slope_zero.mp
      ((c.differentiable (by norm_num) 0).hasDerivAt)
    simpa only [H,zero_add,sub_self,sub_zero,map_smul,map_sub] using strong _ _ hf
  obtain ⟨u,lu⟩ := second_slope ch
  obtain ⟨v,lv⟩ := second_slope c
  have lim := lu.sub (strong _ _ lv)
  suffices HasDerivAt (fun t => L t (deriv F 0)) (u-v) 0 from this.differentiableAt
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine lim.congr' (Eventually.of_forall fun t => ?_)
  simp only [dh,H,zero_add,sub_self,sub_zero,map_smul,map_sub,z,smul_sub]
  abel

end
end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
