/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClockTest

/-! # Periodic speed and its action on the face dual norm -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric Filter Topology

variable {f : TestFace} {w : Label}

theorem clock_periods (vel : ∀ q, fderiv ℝ f.map q (w q • (f.ω,1)) = f.Y (f.map q))
    (d : Plane) (per : ∀ q, f.map (q+d) = f.map q) (q : Plane) : w (q+d) = w q := by
  have e : fderiv ℝ f.map (q+d) = fderiv ℝ f.map q := by
    rw [← fderiv_comp_add_right,funext per]
  have u := vel (q+d)
  rw [e,per,← vel q] at u
  simpa using congrArg Prod.snd (f.emb.immersion q u)

theorem clock_upper (aw : AnalyticOnNhd ℝ w univ)
    (vel : ∀ q, fderiv ℝ f.map q (w q • (f.ω,1)) = f.Y (f.map q)) :
    ∃ M : ℝ, 0 < M ∧ ∀ q, |w q| ≤ M := by
  have cw : ContDiff ℝ 1 (fun z => (w z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp aw.contDiff
  have px (s t) : w (s+2*π,t) = w (s,t) := by
    simpa using clock_periods vel (2*π,0) f.emb.periodicTorus.torusMap_add_θ (s,t)
  have pu (s t) : w (s,t+2*π) = w (s,t) := by
    simpa using clock_periods vel (0,2*π) f.emb.periodicTorus.torusMap_add_φ (s,t)
  obtain ⟨A,pA,bd⟩ := multiplier_bound cw (fun s t => by simp [px]) (fun s t => by simp [pu])
  exact ⟨A,pA,fun q => by simpa [Real.norm_eq_abs] using (bd q).1⟩

theorem clock_dual {T : FaceTest} {D M : ℝ} (aw : AnalyticOnNhd ℝ w univ)
    (bd : ∀ q, |w q| ≤ M) (pd : 0 ≤ D)
    (dual : ∀ φ, Continuous φ → ‖T φ‖^2 ≤ D*faceCost φ) :
    ∀ φ, Continuous φ → ‖weightTest T w φ‖^2 ≤ (D*M^2)*faceCost φ := by
  intro φ cφ
  have cw : Continuous (fun z => (w z : ℂ)) := Complex.continuous_ofReal.comp aw.continuous
  apply (dual _ (cw.mul cφ)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pd
  apply faceCost_mono (cw.mul cφ) cφ
  intro z
  rw [Pi.mul_apply,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (bd z) 2) (sq_nonneg _)

end Persist

end PlasmaLean.Circular.Construction.Flow
