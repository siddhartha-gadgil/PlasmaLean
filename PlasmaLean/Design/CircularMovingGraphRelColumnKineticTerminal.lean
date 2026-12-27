/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKineticSmooth

/-! # Product tests for local three-dimensional kinetic limits -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open Kernel.Local.Reaction Planar
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

variable {T e L b : ℝ} {d : Calibrated} {P : Parameters} {ν : Fin 6 → Space → ℝ}
    {E B : ℝ × Space → Space} {u₀ : Space → Cell} {g : Fin 6 → Spacetime → Space → ℝ}
    {ψ : ℝ × Space → ℝ} {f : Species.Momentum → ℝ}

def terminalSlice (T : ℝ) (z : TestDomain) := (T,z.2)

theorem correction_deriv {h : TestDomain → ℝ} (c : Differentiable ℝ h) (T : ℝ)
    {ε : ℝ} (p : 0 < ε) (b : ∀ z, ‖fderiv ℝ h z‖ ≤ ε) (z : TestDomain) :
    ‖fderiv ℝ (fun y => h y - h (terminalSlice T y)) z‖ ≤ 2*ε ∧
    |h z - h (terminalSlice T z)| ≤ ε * |T-z.1| := by
  let D : DerivSpace := fderiv ℝ h (terminalSlice T z)
  have i := ((hasFDerivAt_const T z (𝕜:=ℝ)).prodMk
    (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt)
  have a := (c z).hasFDerivAt.sub ((c (terminalSlice T z)).hasFDerivAt.comp z i)
  constructor
  · erw [a.fderiv]
    apply (norm_sub_le _ _).trans
    rw [two_mul]
    refine add_le_add (b _) (ContinuousLinearMap.opNorm_le_bound _ p.le ?_)
    intro x
    refine (D.le_opNorm (0,x.2)).trans (mul_le_mul (b _) ?_ (norm_nonneg _) p.le)
    simp only [Prod.norm_def,norm_zero]
    exact max_le_max (norm_nonneg _) le_rfl
  have j := (convex_univ (𝕜:=ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => c y) (fun y _ => b y) (mem_univ (terminalSlice T z)) (mem_univ z)
  simpa [terminalSlice,Prod.norm_def,abs_sub_comm T z.1] using j

theorem smooth_terminal (c : ContDiff ℝ 1 ψ) (k : HasCompactSupport ψ)
    (t : 0 ≤ T) (endp : ∀ x, ψ (T,x) = 0)
    (s : ∀ z, ψ z ≠ 0 → ‖z.2‖ < b-1/4) {ε : ℝ} (p : 0 < ε) :
    ∃ φ : TestDomain → ℝ, ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧
      (∀ x, φ (T,x) = 0) ∧ (∀ z, φ z ≠ 0 → ‖z.2‖ < b-1/8) ∧
      ∀ z, z.1 ∈ Icc 0 T → ‖fderiv ℝ φ z - fderiv ℝ ψ z‖ ≤ 2*ε ∧
        |φ z - ψ z| ≤ ε * |T-z.1| := by
  obtain ⟨g,cg,bg⟩ := smooth_deriv c k p
  let a : ContDiffBump (0:ℝ) := ⟨T+1,T+2,by linarith,by linarith⟩
  let φ (z : TestDomain) := a z.1 * (g z - g (terminalSlice T z))
  have d : ContDiff ℝ 2 φ := (a.contDiff.comp contDiff_fst).mul
    (cg.sub (cg.comp (contDiff_const.prodMk contDiff_snd)))
  have sup : ∀ z, φ z ≠ 0 → ‖z.2‖ < b-1/8 := by
    intro z hz
    by_contra! y
    have u : b-1/4+1/16 ≤ ‖z.2‖ := by linarith
    exact hz (by unfold φ; rw [(bg z).2 _ s u,(bg (terminalSlice T z)).2 _ s u,sub_zero,mul_zero])
  refine ⟨φ,d,?_,fun x => by simp [φ,terminalSlice],sup,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact
      (a.hasCompactSupport.isCompact.prod (isCompact_closedBall (0:Space) (b-1/8)))
    intro z hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz),mem_closedBall_zero_iff.mpr (sup z hz).le⟩
  intro z hz
  have o : z.1 ∈ ball (0:ℝ) a.rIn := by
    rw [mem_ball_zero_iff,Real.norm_of_nonneg hz.1]
    exact hz.2.trans_lt (lt_add_one _)
  have eq : φ - ψ =ᶠ[𝓝 z] (fun y => (g-ψ) y - (g-ψ) (terminalSlice T y)) := by
    filter_upwards [continuous_fst.continuousAt.eventually
      (a.eventuallyEq_one_of_mem_ball o)] with y hy
    simp only [Pi.sub_apply,φ,hy,Pi.one_apply,one_mul,terminalSlice,endp]
    ring
  have dg := cg.differentiable (by norm_num)
  have dc := c.differentiable one_ne_zero
  have j := correction_deriv (dg.sub dc) T p (fun y => by
    rw [fderiv_sub (dg y) (dc y)]
    exact (bg y).1) z
  rw [← eq.fderiv_eq,fderiv_sub (d.differentiable (by norm_num) z) (dc z)] at j
  exact ⟨j.1,by rw [show φ z - ψ z = _ from eq.eq_of_nhds]; exact j.2⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
