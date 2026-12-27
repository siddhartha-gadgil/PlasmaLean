/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonicCompact

/-! # Splitting the drift of the weighted multiplier -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

namespace Harmonic
open AngleTest

open Flight Flight.Species Kernel.Local.Reaction

variable {α A R b : ℝ} {χ f : Y → ℝ} {u : ℝ → ℝ}
    (e : ℝ) (i : Fin 6) (E B : ℝ → Space)

theorem radial_velocity (y : Y) :
    ⟪y.2,(velocityField e E B i y).2⟫ = ⟪y.2,charges e i • E y.1⟫ := by
  have smul_cross (q : ℝ) (a b : Space) : cross (q • a) b = q • cross a b := by
    ext j; fin_cases j <;> simp [cross,crossProduct]
  change ⟪y.2,force e (E y.1) (B y.1) i y.2⟫ = _
  unfold force Average.V
  rw [real_inner_smul_right,inner_add_right,smul_cross,real_inner_smul_right,
    inner_cross_left_self,mul_zero,add_zero,real_inner_smul_right]

/-- Product rule, with the magnetic component cancelled before integration. -/
theorem weight_drift (h : Annulus b R χ) (d : Profile u) (y : Y) :
    fderiv ℝ (weight χ u) y (velocityField e E B i y) =
      weight χ (radialSlope u) y * ⟪y.2,charges e i • E y.1⟫ +
      deriv beta y.1 * (velocityField e E B i y).1 * χ y * u ‖y.2‖ +
      beta y.1 * fderiv ℝ χ y (velocityField e E B i y) * u ‖y.2‖ := by
  by_cases k : ‖y.2‖ < b
  · have t : ∀ᶠ x : Y in 𝓝 y, ‖x.2‖ < b :=
      continuous_snd.norm.continuousAt.eventually (gt_mem_nhds k)
    have a : χ =ᶠ[𝓝 y] fun _ => 0 := t.mono fun x hx => h.off x hx
    have m : weight χ u =ᶠ[𝓝 y] fun _ => 0 := t.mono fun x hx => by simp [weight,h.off x hx]
    rw [m.fderiv_eq,a.fderiv_eq]
    simp [weight,h.off _ k]
  have p := h.pos.trans_le (not_lt.mp k)
  let V := velocityField e E B i y
  let z := fun t : ℝ => y + t • V
  have z0 : z 0 = y := by simp [z]
  have j : HasDerivAt z V 0 := by
    simpa [z] using ((hasDerivAt_id' (0:ℝ)).smul_const V).const_add y
  have l := (weight_smooth h d.smooth).differentiable (by simp) (z 0)
  have a := l.hasFDerivAt.comp_hasDerivAt 0 j
  have g := ((beta_smooth.differentiable (by simp) (z 0).1).hasDerivAt.comp 0 j.fst).mul
    ((h.smooth.differentiable (by simp) (z 0)).hasFDerivAt.comp_hasDerivAt 0 j)
  have r := Compensated.norm_rate j.snd (by simpa [z0] using p)
  have w := g.mul (((d.smooth ‖(z 0).2‖ (by rwa [z0])).differentiableAt
    (by simp)).hasDerivAt.comp 0 r)
  have eq := a.unique w
  simp only [Pi.mul_apply,Function.comp_apply,z0,V,radial_velocity] at eq
  rw [eq]
  unfold weight radialSlope
  ring

def transport (χ : Y → ℝ) (u : ℝ → ℝ) (y : Y) :=
  deriv beta y.1 * (velocityField e E B i y).1 * χ y * u ‖y.2‖

theorem transport_bound (h : Annulus b R χ) (d : Profile u) (y : Y) :
    |transport e i E B χ u y| ≤ weight χ u y := by
  by_cases k : ‖y.2‖ < b
  · simp [transport,weight,h.off y k]
  have p := d.pos _ (h.pos.trans_le (not_lt.mp k))
  have v : |(velocityField e E B i y).1| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans (Average.V_bound (masses_pos i) y.2)
  simp only [transport,weight,abs_mul,abs_of_nonneg (h.nonneg y),abs_of_nonneg p]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (abs_nonneg _) v).trans (beta_slope _)) (h.nonneg y)) p

end Harmonic
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
