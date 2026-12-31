/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditPressureStripInput

/-! # Control of the pressure state by the stated norm on periodic parts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

namespace PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

variable {s t ρ K ω e : ℝ} {g h l : Labels} {H G : Hamiltonian} {z : Angles}

private theorem dxp {z : Angles} (m : g.Smooth s) (hz : z ∈ strip s) (d : Angles) :
    fderiv ℂ (xp g) z d = fderiv ℂ g.X z d - d.1 := by
  have h := ((m.x z hz).differentiableAt (by norm_num)).hasFDerivAt.fun_sub hasFDerivAt_fst
  exact DFunLike.congr_fun h.fderiv d

private theorem dwp {z : Angles} (m : g.Smooth s) (hz : z ∈ strip s) (d : Angles) :
    fderiv ℂ (wp g) z d = fderiv ℂ g.W z d - g.b*d.1 - g.c*d.2 := by
  have h := (((m.w z hz).differentiableAt (by norm_num)).hasFDerivAt.fun_sub
    (hasFDerivAt_fst.const_mul g.b)).fun_sub (hasFDerivAt_snd.const_mul g.c)
  exact DFunLike.congr_fun h.fderiv d

/-- In particular the printed sum of the two period differences and the six
uniform errors controls the full state, including the unbounded potential's
first derivatives. -/
theorem Size.state_bound (b : Size s g h e) (G : g.Smooth s) (D : h.Smooth s)
    (hz : z ∈ strip s) : dist (g.state z) (h.state z) ≤ e := by
  obtain ⟨A,W,Xa,Xu,Wa,Wu,bd,pt⟩ := b
  obtain ⟨x,w,xa,xu,wa,wu⟩ := pt z hz
  have X : ‖g.X z - h.X z‖ ≤ A := by simpa only [xp,sub_sub_sub_cancel_right] using x
  simp only [dxp G hz,dxp D hz,sub_sub_sub_cancel_right] at xa xu
  simp only [dwp G hz,dwp D hz,mul_one,mul_zero,sub_zero] at wa wu
  have mw {u v a b : ℂ} {r : ℝ} (i : ‖u - a - (v - b)‖ ≤ r) :
      ‖u-v‖ ≤ r + ‖a-b‖ := by
    rw [show u-v = u-a-(v-b)+(a-b) by ring]
    exact (norm_add_le _ _).trans (add_le_add_left i _)
  have a := mw wa
  have u := mw wu
  have x₀ := (norm_nonneg _).trans X
  have w₀ := (norm_nonneg _).trans w
  have a₀ := (norm_nonneg _).trans xa
  have u₀ := (norm_nonneg _).trans xu
  have p := (norm_nonneg _).trans wa
  have q := (norm_nonneg _).trans wu
  have pb := norm_nonneg (g.b-h.b)
  have pc := norm_nonneg (g.c-h.c)
  simp only [Labels.state,readState,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    max_le_iff]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

end PressureAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
