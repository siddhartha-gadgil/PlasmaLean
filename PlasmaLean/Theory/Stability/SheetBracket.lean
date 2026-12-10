/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Stability.SheetAlignment

/-!
# Tangent magnetic shear at an aligned point of a pressure sheet

The squared-strength jump is constant along every surface curve. For vacuum
fields the resulting tangential acceleration identity determines the Lie bracket
at an isolated alignment from the intrinsic curvature of the core field line.
-/
public section
noncomputable section
namespace PlasmaLean.Stability.SheetBracket

open Fields Filter
open scoped Topology RealInnerProductSpace

/-- Differentiate the physical jump along one interface curve. Only the
one-sided fields' differentiable extensions and equality on the curve are used. -/
theorem equal_tangent_acceleration {core vac : Space → Space} {curve : ℝ → Space}
    {v : Space} {Dc Dv : Space →L[ℝ] Space} {P : ℝ}
    (hc : HasFDerivAt core Dc (curve 0)) (hv : HasFDerivAt vac Dv (curve 0))
    (hcurlC : Vacuum.curlOp Dc = 0) (hcurlV : Vacuum.curlOp Dv = 0)
    (hcurve : HasDerivAt curve v 0)
    (hjump : ∀ᶠ s in 𝓝 0, ‖vac (curve s)‖ ^ 2 - ‖core (curve s)‖ ^ 2 = P) :
    ⟪v, Dv (vac (curve 0))⟫ = ⟪v, Dc (core (curve 0))⟫ := by
  have h1 := (hv.comp_hasDerivAt 0 hcurve).norm_sq
  have h2 := (hc.comp_hasDerivAt 0 hcurve).norm_sq
  have heq : (fun _ : ℝ => P) =ᶠ[𝓝 0]
      (fun s => ‖vac (curve s)‖ ^ 2 - ‖core (curve s)‖ ^ 2) := hjump.mono fun _ h => h.symm
  have hzero := ((h1.sub h2).congr_of_eventuallyEq heq).unique (hasDerivAt_const 0 P)
  simp only [Function.comp_apply] at hzero
  rw [← Vacuum.inner_map_comm_of_curlOp_eq_zero hcurlV,
    ← Vacuum.inner_map_comm_of_curlOp_eq_zero hcurlC]
  simpa only [real_inner_comm (Dv v), real_inner_comm (Dc v)] using (by
    linarith only [hzero] : ⟪vac (curve 0), Dv v⟫ = ⟪core (curve 0), Dc v⟫)

/-- Projection of the ambient Lie bracket to a surface tangent test vector.
The fields need only be parallel at the point in question. -/
theorem aligned_bracket (v H : Space) (Dc Dv : Space →L[ℝ] Space) (k : ℝ)
    (ht : ⟪v, Dv (k • H)⟫ = ⟪v, Dc H⟫) :
    k * ⟪v, Dv H - Dc (k • H)⟫ = (1 - k ^ 2) * ⟪v, Dc H⟫ := by
  simp only [map_smul, real_inner_smul_right] at ht
  simp only [inner_sub_right, map_smul, real_inner_smul_right]
  linear_combination ht

/-- For the transverse unit tangent v, the hypotheses identify geodesic
curvature and enforce normal stress balance. The resulting quantity enters
the variable-coefficient localized energy test. -/
theorem bracket_curvature (v H : Space) (Dc Dv : Space →L[ℝ] Space) (k μ p κ : ℝ)
    (ht : ⟪v, Dv (k • H)⟫ = ⟪v, Dc H⟫)
    (hcurv : ⟪v, Dc H⟫ = ‖H‖ ^ 2 * κ)
    (hjump : ‖k • H‖ ^ 2 - ‖H‖ ^ 2 = 2 * μ * p) :
    k * ⟪v, Dv H - Dc (k • H)⟫ = -(2 * μ * p) * κ := by
  rw [aligned_bracket _ _ _ _ _ ht, hcurv]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hjump
  linear_combination -κ * hjump

end PlasmaLean.Stability.SheetBracket
