/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTranslatedStep

/-! # Canonical analytic data for a translated step -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

structure CanonicalData (P : Angles → Angles) (X : ℂ → Angles)
    (Ω b M ε e J R : ℝ) : Prop extends Geometry P X (fun _ => 1) Ω b M where
  periods : Periods P X (fun _ => 1)
  real : Reality P X (fun _ => 1)
  two : 2 ≤ M
  pj : 0 ≤ J
  pr : 0 < R
  slope : ∀ z : ℂ, |z.im| < b → ‖deriv X z - (1,0)‖ ≤ ε
  tube : ∀ z : ℂ, |z.im| < b → ∀ y ∈ Metric.closedBall (X z) R,
    DifferentiableAt ℂ P y ∧ DifferentiableAt ℂ (fderiv ℂ P) y ∧
      ‖fderiv ℂ (fderiv ℂ P) y‖ ≤ J
  shear : ∀ z : ℂ, |z.im| < b → ‖torsion P X (fun _ => 1) Ω z‖ ≤ M
  small : ∀ z : ℂ, |z.im| < b → ‖residual P X Ω z‖ ≤ e

variable {P : Angles → Angles} {X : ℂ → Angles} {Ω b M ε e J R : ℝ}

theorem CanonicalData.bands (h : CanonicalData P X Ω b M ε e J R) :
    Band b (2*M^4*e) (fun z => (forcing P X (fun _ => 1) Ω z).1) ∧
    Band b (2*M^4*e) (fun z => (forcing P X (fun _ => 1) Ω z).2) ∧ Band b M (torsion P X (fun _ => 1) Ω) := by
  have pos : 0 < M := zero_lt_one.trans_le h.one
  have bd (z : ℂ) (hz : |z.im| < b) : ‖forcing P X (fun _ => 1) Ω z‖ ≤ 2*M^4*e := by
    refine (h.forcing_bound hz).trans ((mul_le_mul_of_nonneg_left (h.small _ hz)
      (by positivity : 0 ≤ 2*M^4)))
  have dp (z : ℂ) (hz : |z.im| < b) := (h.tube z hz _ (Metric.mem_closedBall_self h.pr.le)).2.1
  exact ⟨⟨fun _ hz => (h.forcing_hol (fun _ _ => differentiableAt_const _) hz).fst,fun z hz => (norm_fst_le _).trans (bd z hz),
    fun z => congrArg Prod.fst (h.periods.forcing_per Ω z)⟩,
    ⟨fun _ hz => (h.forcing_hol (fun _ _ => differentiableAt_const _) hz).snd,fun z hz => (norm_snd_le _).trans (bd z hz),
    fun z => congrArg Prod.snd (h.periods.forcing_per Ω z)⟩,
    ⟨fun _ hz => h.torsion_hol (fun _ _ => differentiableAt_const _) dp hz,h.shear,h.periods.torsion_per Ω⟩⟩



theorem CanonicalData.taylor (h : CanonicalData P X Ω b M ε e J R)
    {z : ℂ} (hz : |z.im| < b) {v : Angles} {r : ℝ} (mv : ‖v‖ ≤ r) (fits : r ≤ R) :
    ‖P (X z + v) - (P (X z) + jac P X z v)‖ ≤ J*r^2 := by
  have right : X z + v ∈ Metric.closedBall (X z) R := by
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    exact mv.trans fits
  have sub := (convex_closedBall (X z) R).segment_subset (Metric.mem_closedBall_self h.pr.le) right
  have tube := fun y hy => h.tube z hz y (sub hy)
  exact (taylor_estimate (fun y hy => (tube y hy).1)
    (lip_of_second (fun y hy => (tube y hy).2.1) (fun y hy => (tube y hy).2.2)) h.pj).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) mv 2) h.pj)

def wallMove (M K : ℝ) := 2*M^2*(K*(2*M^4))
def wallError (M K J : ℝ) := 2*(K*(2*M^4))*(3*M^4)+J*(wallMove M K)^2

theorem wall_error_bound {σ K : ℝ} (hm : 1 ≤ M) (hk : 1 ≤ K)
    (p : 0 < σ) (u : σ ≤ 1) :
    let r := K*(2*M^4*e)/σ^21
    (r+r)*(e*(3*M^4)/σ)+J*(wallMove M K*e/σ^21)^2 ≤ wallError M K J*e^2/σ^42 := by
  intro r
  have pm : 0 < M := by linarith
  have pk : 0 < K := by linarith
  calc
    _ = 2*(K*(2*M^4))*(3*M^4)*e^2/σ^22+J*(wallMove M K*e/σ^21)^2 := by
      unfold r
      field_simp
      ring
    _ ≤ 2*(K*(2*M^4))*(3*M^4)*e^2/σ^42+J*(wallMove M K*e/σ^21)^2 := by
      exact add_le_add_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_of_le_one p.le u (by norm_num : 22 ≤ 42))) _
    _ = _ := by unfold wallError; field_simp

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
