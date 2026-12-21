/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWireSmooth

/-! # Radial cancellation for a smoothed current on a spherical loop -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Fields MeasureTheory Real
open scoped ContDiff Interval

/-- If the centre line lies on a sphere, the radial projection of the
current integrand is an exact derivative around the loop. -/
theorem wire_radial {K : Set Space} {γ : ℝ → Space} {f : ℝ → ℝ} {y : Space} {r : ℝ}
    (hf : ContDiff ℝ ∞ f) (ok : LoopOK K γ) (rad : ∀ t, ‖γ t - y‖ = r)
    (b : ℝ) (x : Space) : inner ℝ (x-y) (wireCurrent f b γ x) = 0 := by
  let u := fun t => inner ℝ (x-y) (γ t-y)
  let w := fun s => wireWeight f (‖x-y‖^2 - 2*s + r^2)
  let F := fun s => ∫ a in (0:ℝ)..s, w a
  let J := fun t => wireWeight f (‖x - γ t‖^2) • deriv γ t
  let L := innerSL ℝ (x-y)
  have hw : Continuous w := (wireWeight_smooth hf).continuous.comp (by fun_prop)
  have dF (s) : HasDerivAt F (w s) s :=
    intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable _ _)
      (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt
  have cw (t) : w (u t) = wireWeight f (‖x - γ t‖^2) := by
    unfold w u
    rw [← rad t, ← norm_sub_sq_real, sub_sub_sub_cancel_right]
  have d (t) : HasDerivAt (F ∘ u) (L (J t)) t := by
    have du : HasDerivAt u (L (deriv γ t)) t := by
      have dg := ((ok.1.differentiable (by simp) t).hasDerivAt).sub_const y
      simpa only [u,L,innerSL_apply_apply,inner_zero_left,add_zero] using (hasDerivAt_const t (x-y)).inner ℝ dg
    have h := (dF (u t)).comp t du
    rw [cw] at h
    simpa only [J,map_smul,smul_eq_mul] using h
  have cj : Continuous J := by
    have cg := ok.1.continuous
    exact ((wireWeight_smooth hf).continuous.comp
      (((continuous_const.sub cg).norm).pow 2)).smul ((ok.1.fderiv_right
        (m := ∞) (by simp)).clm_apply (contDiff_const (c := (1:ℝ)))).continuous
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2*π)
    (fun t _ => d t) ((L.continuous.comp cj).intervalIntegrable _ _)
  have per : u (2*π) = u 0 := by
    have e : γ (2*π) = γ 0 := by simpa using ok.2.1 0
    simp [u,e]
  change L ((b/(4*π)) • ∫ t in (0:ℝ)..2*π, J t) = 0
  rw [map_smul, ← L.intervalIntegral_comp_comm (cj.intervalIntegrable _ _), eq]
  simp [per]

end PlasmaLean.Circular.CoilControl
