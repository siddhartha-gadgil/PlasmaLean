/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoilFilaments

/-! # Normalizing dipole frames without changing their controls -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields Real
open scoped ContDiff

theorem round_frame {K : Set Space} (m : Frame K) :
    ∃ (u v : Space) (a : ℝ), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧
      LinearIndependent ℝ ![u,v] ∧ cross m.u m.v = a • cross u v := by
  let v := ‖m.v‖⁻¹ • m.v
  have hn : m.v ≠ 0 := (linearIndependent_fin2.mp m.independent).1
  have hv : ‖v‖ = 1 := by
    simp [v,norm_smul,hn]
  let w := m.u - inner ℝ m.u v • v
  have hw : w ≠ 0 := by
    intro h
    have eq := (sub_eq_zero.mp h).symm
    unfold v at eq
    rw [smul_smul] at eq
    exact (linearIndependent_fin2.mp m.independent).2 _ eq
  let u := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,hw]
  have ort : inner ℝ u v = 0 := by
    simp [u,w,inner_sub_left,real_inner_smul_left,hv]
  refine ⟨u,v,‖w‖ * ‖m.v‖,hu,hv,ort,?_,?_⟩
  · apply Orthonormal.linearIndependent
    apply orthonormal_iff_ite.mpr
    have ort' := (real_inner_comm u v).trans ort
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hu,hv,ort,ort']
  · have vi : ‖m.v‖ • v = m.v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hn) _
    have ui : ‖w‖ • u = w := smul_inv_smul₀ (norm_ne_zero_iff.mpr hw) _
    have zz : crossBilinear v v = 0 := by
      rw [crossBilinear_apply]
      ext i
      fin_cases i <;> simp [cross,crossProduct,mul_comm]
    calc
      _ = crossBilinear w (‖m.v‖ • v) := by
        simp only [w,map_sub,map_smul,sub_apply,
          smul_apply,zz,smul_zero,sub_zero]
        rw [← map_smul,vi,crossBilinear_apply]
      _ = _ := by
        rw [← crossBilinear_apply,← smul_smul,← map_smul,← smul_apply,← map_smul,ui]

theorem round_dipole {K : Set Space} (m : Frame K) (μ : ℝ) (n : ℕ) :
    ∃ (u v : Space) (a : ℝ), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧
      LinearIndependent ℝ ![u,v] ∧ jet K n (dipole μ m.centre m.u m.v) =
        a • jet K n (dipole μ m.centre u v) := by
  obtain ⟨u,v,a,hu,hv,h,ind,eq⟩ := round_frame m
  refine ⟨u,v,a,hu,hv,h,ind,?_⟩
  have sm (p q : Space) (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ (dipole μ m.centre p q) x :=
    (divided_regular μ m.centre p q (show x ≠ m.centre from fun e => m.outside (e ▸ hx))).comp
      x (contDiffAt_const.prodMk contDiffAt_id)
  funext i
  apply ContinuousMap.ext
  intro x
  change jet K n _ i x = a • jet K n _ i x
  rw [jet_apply (sm m.u m.v),jet_apply (sm u v)]
  have hx : (x : Space) ≠ m.centre := fun e => m.outside (e ▸ x.property)
  have he : dipole μ m.centre m.u m.v =ᶠ[𝓝 (x : Space)]
      fun y => a • dipole μ m.centre u v y := by
    filter_upwards [isOpen_ne_fun continuous_id (continuous_const (y := m.centre)) |>.mem_nhds hx]
      with y hy
    change y ≠ m.centre at hy
    rw [dipole_value _ _ _ _ hy,dipole_value _ _ _ _ hy,eq,map_smul,smul_comm]
  have he' : dipole μ m.centre m.u m.v =ᶠ[𝓝[univ] (x : Space)]
      fun y => a • dipole μ m.centre u v y := by simpa using he
  have eh := he'.iteratedFDerivWithin_eq (𝕜 := ℝ) he.eq_of_nhds i.val
  rw [iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at eh
  exact eh.trans (iteratedFDeriv_const_smul_apply (a := a) (i := i.val)
    ((sm u v x x.property).of_le (by simp)))

end PlasmaLean.Circular.CoilControl
