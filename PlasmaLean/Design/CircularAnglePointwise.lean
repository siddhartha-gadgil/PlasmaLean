/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularAngleEnergy

/-! # Uniform poloidal derivative estimate from the irrational seed flow -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Metric
open scoped RealInnerProductSpace

theorem angle_pointwise {K : Map3} {B : Space → Space} {ω c D M : ℝ}
    (h : ImmersedSeed K (B ∘ K) ω) (irr : Irrational ω)
    (db : ∀ z, DifferentiableAt ℝ B (K z)) (pc : 0 < c) (pd : 0 < D) (pm : 0 < M)
    (clock : ∀ z, ∃ w : ℝ, |w| ≤ M ∧ fderiv ℝ K z (ω,1) = w • B (K z)) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ {x r b : ℝ} (a : WindingTrace K (B ∘ K) (u^3) x r b)
      (V : Space → Space), (∀ z, DifferentiableAt ℝ V (K z)) → (∀ z, V (K z) = a.X z) →
      (∀ z, ‖V (K z)-B (K z)‖ ≤ u^2*D ∧
        ‖fderiv ℝ V (K z)-fderiv ℝ B (K z)‖ ≤ u^2*D) →
      ∀ z, |⟪(u^2)⁻¹ • (V (K z)-B (K z)), fderiv ℝ K z (1,0)⟫ - (u^2)⁻¹*b| < c := by
  obtain ⟨L,pl,lip⟩ := angle_lipschitz h.ak h.kx h.ku pd
  obtain ⟨δ,pδ,avg⟩ := angle_average irr pc pl
  have tiny : ∀ᶠ u : ℝ in 𝓝[>] 0, M*(u+u^2*D^2/2) < δ :=
    (show Continuous (fun u : ℝ => M*(u+u^2*D^2/2)) by fun_prop).continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (by simpa using pδ : M*(0+0^2*D^2/2) < δ))
  filter_upwards [tiny,self_mem_nhdsWithin] with u sm pu
  change 0 < u at pu
  intro x r b a V dv val bd
  let Y := (u^2)⁻¹ • (V-B)
  let f := (u^2)⁻¹ • (a.F-h.F)
  have da : Differentiable ℝ a.F := a.af.contDiff.differentiable (n := 1) (by norm_num)
  have dh : Differentiable ℝ h.F := h.af.contDiff.differentiable (n := 1) (by norm_num)
  have df : Differentiable ℝ f := (da.sub dh).const_smul _
  have dual (z v) : fderiv ℝ f z v = ⟪Y (K z), fderiv ℝ K z v⟫ := by
    unfold f Y
    rw [fderiv_const_smul ((da z).sub (dh z)),fderiv_sub (da z) (dh z)]
    simp only [Pi.smul_apply,Pi.sub_apply,val,real_inner_smul_left,inner_sub_left,
      a.dual,smul_apply,sub_apply,smul_eq_mul]
    rw [← h.pot]; rfl
  have fx (x y) : f (x+2*π,y) = f (x,y)+2*π*((u^2)⁻¹*b) := by
    simp only [f,Pi.smul_apply,Pi.sub_apply,a.fx,h.fx,smul_eq_mul]
    ring
  have fu (x y) : f (x,y+2*π) = f (x,y)+2*π*((u^2)⁻¹*(a.c-h.c)) := by
    simp only [f,Pi.smul_apply,Pi.sub_apply,a.fu,h.fu,smul_eq_mul]
    ring
  have along (z) : |fderiv ℝ f z (ω,1)| ≤ δ := by
    obtain ⟨w,bw,e⟩ := clock z
    rw [dual,e,real_inner_smul_right,abs_mul]
    have en : ‖V (K z)‖^2 = ‖B (K z)‖^2 + 2*u^3 := by rw [val]; exact a.jump z
    exact (mul_le_mul bw (angle_energy pu (bd z).1 en) (abs_nonneg _) pm.le).trans sm.le
  obtain ⟨dy,by',dy'⟩ := angle_scale pu db dv bd
  have step (z w) : |fderiv ℝ f z (1,0) - fderiv ℝ f w (1,0)| ≤ L*‖z-w‖ := by
    rw [dual,dual]
    exact lip Y dy by' dy' z w
  intro z
  have hz := avg _ _ _ df fx fu along step z
  rw [dual] at hz
  exact hz

end PlasmaLean.Circular.Construction.Flow
