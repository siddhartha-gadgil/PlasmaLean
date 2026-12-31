/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNewtonData

/-! # Transport and variation of the inverse area density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open RotationSeries

namespace NewtonAudit
variable {P : Angles → Angles} {ρ : Angles → ℂ} {X X₀ : ℂ → Angles}
  {Ω b b₀ σ m c e d s : ℝ}

def frameBound (m : ℝ) := m^3+m+2

theorem Tube.geometry (a : Tube P ρ X Ω b σ m s) (x : Curve X b) (pm : 1 ≤ m)
    (ps : 0 < σ) (tan : ∀ z : ℂ, |z.im| < b → ‖deriv X z‖ ≤ m+2)
    (err : ∀ z : ℂ, |z.im| < b → ‖P (X z) - X (z+Ω)‖ < σ) :
    Geometry P X (recArea ρ) Ω b (frameBound m) := by
  have p : 0 < m := by linarith
  have le : m + 2 ≤ frameBound m := by unfold frameBound; linarith [pow_pos p 3]
  have sub : m ≤ frameBound m := by linarith
  have pt (z : ℂ) (hz : |z.im| < b) := a.patch z hz _ (Metric.mem_ball_self ps)
  have px (z : ℂ) (hz : |z.im| < b) : 1/m ≤ ‖(deriv X z).1‖ :=
    (a.slope z hz).trans (Complex.re_le_norm _)
  have ang (z : ℂ) (hz : |z.im| < b) : 0 < ‖(deriv X z).1‖ :=
    (one_div_pos.mpr p).trans_le (px z hz)
  have mem (z : ℂ) (hz : |z.im| < b) :
      P (X z) ∈ Metric.ball (X (z+Ω)) σ := by rw [Metric.mem_ball,dist_eq_norm]; exact err z hz
  refine ⟨pm.trans sub,x.hol,fun z hz => (pt z hz).dp,
    fun z hz => norm_pos_iff.mp (ang z hz),fun z hz => inv_ne_zero (pt z hz).nz,
    fun z hz => (tan z hz).trans le,fun z hz => (pt z hz).reciprocal.trans sub,
    ?_,?_,fun z hz => (pt z hz).first.trans sub,?_,?_⟩
  · intro z hz
    rw [norm_inv]
    exact ((inv_le_iff_one_le_mul₀ (ang z hz)).mpr
      (by rw [mul_comm]; exact (div_le_iff₀ p).mp (px z hz))).trans sub
  · intro z hz
    rw [recArea,inv_inv]
    exact (pt z hz).density.trans sub
  · intro z hz
    have n := (pt z hz).nz
    have n' := (a.patch (z+Ω) (by simpa) _ (mem z hz)).nz
    rw [RotationSeries.jac,recArea,recArea]
    field_simp
    rw [mul_comm]
    exact a.area z hz (mem z hz)
  intro z hz
  let w := X (z+Ω)
  have h := a.patch (z+Ω) (by simpa)
  have k := h _ (mem z hz)
  have v := h _ (Metric.mem_ball_self ps)
  have lip : ‖ρ (P (X z)) - ρ w‖ ≤ m * ‖P (X z) - w‖ :=
    (convex_ball w σ).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => (h y hy).dr) (fun y hy => (h y hy).change) (Metric.mem_ball_self ps) (mem z hz)
  change ‖(ρ (P (X z)))⁻¹ - (ρ w)⁻¹‖ ≤ frameBound m * ‖P (X z) - w‖
  rw [show (ρ (P (X z)))⁻¹ - (ρ w)⁻¹ =
      (ρ (P (X z)))⁻¹ * (ρ w)⁻¹ * (ρ w - ρ (P (X z))) by
    have := v.nz
    have := k.nz
    unfold w
    field_simp, norm_mul,norm_mul,norm_sub_rev (ρ w)]
  refine (mul_le_mul (mul_le_mul k.reciprocal v.reciprocal (norm_nonneg _) p.le)
    lip (norm_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold frameBound; nlinarith) (norm_nonneg _)


end NewtonAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
