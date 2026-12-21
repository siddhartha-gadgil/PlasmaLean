/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitJoint
public import PlasmaLean.Design.CircularSlitLabels

/-! # Propagation of the seed balance to the complex strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

theorem Labels.Smooth.differentiable_state {s : ℝ} {g : Labels} (sm : g.Smooth s)
    {z : Angles} (hz : z ∈ strip s) : DifferentiableAt ℂ g.state z := by
  have x := (sm.x z hz).differentiableAt (by norm_num)
  have dx := ((sm.x z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have dw := ((sm.w z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact x.prodMk ((dx.clm_apply (differentiableAt_const _)).prodMk
    ((dx.clm_apply (differentiableAt_const _)).prodMk
      ((dw.clm_apply (differentiableAt_const _)).prodMk (dw.clm_apply (differentiableAt_const _)))))

namespace ComplexMetric
open JetData

theorem balance {s ω : ℝ} {l : Labels} {f : ComplexMetric} {n : ℕ}
    (sm : l.Smooth s) (control : ∀ z ∈ strip s, f.Control ω n 0 z (l.state z))
    (real : ∀ z, energy (f.H 0 (embedPoint z)) (l.state (embedPoint z)) = 0 ∧
      winding ω (f.V 0 (embedPoint z)) (l.state (embedPoint z)) = 0) :
    ∀ z ∈ strip s, errorSize ω (f.H 0 z) (f.V 0 z) (l.state z) = 0 := by
  let E : Angular := fun z => energy (f.H 0 z) (l.state z)
  let R : Angular := fun z => winding ω (f.V 0 z) (l.state z)
  have hol (z) (hz : z ∈ strip s) : DifferentiableAt ℂ E z ∧ DifferentiableAt ℂ R z := by
    have d : DifferentiableAt ℂ (fun w : Angles => ((0:ℂ),w,l.state w)) z :=
      (differentiableAt_const _).prodMk (differentiableAt_id.prodMk (sm.differentiable_state hz))
    have h := control z hz
    obtain ⟨a,b⟩ := h.good.errors h.jac ω
    exact ⟨a.comp (f := fun w => (0,w,l.state w)) z d,
      b.comp (f := fun w => (0,w,l.state w)) z d⟩
  have zero (z) (_ : z ∈ strip s) : DifferentiableAt ℂ (fun _ : Angles => (0:ℂ)) z :=
    differentiableAt_const _
  intro z hz
  have e := strip_identity (fun w hw => (hol w hw).1) zero (fun x y => (real (x,y)).1) z hz
  have r := strip_identity (fun w hw => (hol w hw).2) zero (fun x y => (real (x,y)).2) z hz
  change max ‖E z‖ (max ‖R z‖ ‖R z / _‖) = 0
  simp [e,r]

end ComplexMetric
end PlasmaLean.Circular.CoilControl.Newton
