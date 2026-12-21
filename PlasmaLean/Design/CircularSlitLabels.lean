/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitControl

/-! # Continuity and constant pressure dependence of the initial labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
namespace Labels.Smooth

variable {s : ℝ} {g : Labels}

theorem continuous_state (sm : g.Smooth s) {z : Angles} (hz : z ∈ strip s) :
    ContinuousAt g.state z := by
  have x := (sm.x z hz).continuousAt
  have dx := ((sm.x z hz).fderiv_right (m := 1) (by norm_num)).continuousAt
  have dw := ((sm.w z hz).fderiv_right (m := 1) (by norm_num)).continuousAt
  exact x.prodMk ((dx.clm_apply continuousAt_const).prodMk
    ((dx.clm_apply continuousAt_const).prodMk
      ((dw.clm_apply continuousAt_const).prodMk (dw.clm_apply continuousAt_const))))

theorem constant_disc (sm : g.Smooth s) (re : g.real) {r : ℝ} (le : r ≤ s)
    (ρ : ℝ) : OnDisc (fun _ => g) ρ r := by
  refine ⟨fun _ _ => ?_,fun _ _ _ => re,differentiableOn_const _,
    fun _ _ => differentiableOn_const _,fun _ _ => differentiableOn_const _⟩
  exact ⟨fun z hz => sm.x z (smaller le hz),fun z hz => sm.w z (smaller le hz),
    sm.xa,sm.xu,sm.wa,sm.wu⟩

end Labels.Smooth
end PlasmaLean.Circular.CoilControl.Newton
