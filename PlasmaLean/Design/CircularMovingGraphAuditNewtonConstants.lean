/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNewtonAdvance
public import PlasmaLean.Design.CircularMovingGraphAuditNewtonStep

/-! # One choice of constants for all strip widths -/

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
  {Ω b b₀ σ m c e d : ℝ}

def constant (m c : ℝ) :=
  let M := frameBound m
  let K := shearBound m c
  max 1 (max (radiusCost M K * scale m c)
    (c * nonlinearCost M K ((m+2)*m) (m/c) * (scale m c)^2))

theorem constant_one (m c : ℝ) : 1 ≤ constant m c := le_max_left _ _

theorem movement (pe : 0 ≤ e) (p : 0 < d) :
    stepRadius (frameBound m) (shearBound m c) (scale m c*e) d ≤
      constant m c*e/d^4 := by
  rw [stepRadius,← mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) pe)
    (by positivity)

theorem final_defect (m c e d : ℝ) :
    c * nonlinearCost (frameBound m) (shearBound m c) ((m+2)*m) (m/c) *
      (scale m c*e)^2/d^8 ≤ constant m c*e^2/d^8 := by
  rw [mul_pow,← mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
    (sq_nonneg _)) (by positivity)

theorem fits_budget {C a : ℝ} (ps : 0 < σ) (one : 1 ≤ C) (p : 0 < d) (u : d ≤ 1)
    (pa : 0 < a) (ua : a ≤ 1) (pe : 0 ≤ e) (sm : e ≤ σ/(2*C)*(a^4*d)) :
    e < σ ∧ C*e/a^4 ≤ σ/2 ∧ C*e/a^4/d ≤ σ/2 := by
  have pc : 0 < C := by linarith
  have bd : C*e/a^4/d ≤ σ/2 := by
    rw [div_div,div_le_iff₀ (by positivity : 0 < a^4*d)]
    apply (mul_le_mul_of_nonneg_left sm pc.le).trans
    exact le_of_eq (by field_simp)
  have le : e ≤ C*e := le_mul_of_one_le_left pe one
  have mv : C*e/a^4 ≤ C*e/a^4/d := le_div_self (by positivity) p u
  have q : C*e ≤ C*e/a^4 := le_div_self (by positivity) (by positivity) (pow_le_one₀ pa.le ua)
  exact ⟨by linarith,mv.trans bd,bd⟩

theorem fits {C : ℝ} (ps : 0 < σ) (one : 1 ≤ C) (p : 0 < d) (u : d ≤ 1)
    (pe : 0 ≤ e) (sm : e ≤ σ/(2*C)*d^5) :
    e < σ ∧ C*e/d^4 ≤ σ/2 ∧ C*e/d^5 ≤ σ/2 := by
  simpa only [div_div,← pow_succ] using
    fits_budget ps one p u p u pe (by simpa only [← pow_succ] using sm)

theorem Near.compose {Y : ℂ → Angles} {w U V : ℝ} (a : Near X X₀ b σ)
    (inc : w ≤ b) (pu : 0 ≤ U) (pv : 0 ≤ V) (hu : U ≤ σ/2) (hv : V ≤ σ/2)
    (bounds : ∀ z : ℂ, |z.im| < w → ‖Y z-X z‖ ≤ U ∧ ‖deriv Y z-deriv X z‖ ≤ V) :
    Near Y X₀ w (2*σ) := by
  obtain ⟨u,v,p,q,h,k⟩ := a
  refine ⟨U+u,V+v,by positivity,by positivity,by linarith,?_⟩
  intro z hz
  have l := k z (hz.trans_le inc)
  have r := bounds z hz
  exact ⟨(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add r.1 l.1),
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add r.2 l.2)⟩


end NewtonAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
