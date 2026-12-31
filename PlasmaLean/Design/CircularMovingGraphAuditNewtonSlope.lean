/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNewtonCrossing
public import PlasmaLean.Design.CircularMovingGraphAuditNewtonData

/-! # Slope control converts a real intersection into a residual bound -/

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

theorem Data.tangent_bound (a : Data P ρ X₀ Ω b₀ σ m s) (unit : σ ≤ 1)
    (r : b ≤ b₀) (h : Near X X₀ b (2*σ)) {z : ℂ} (hz : |z.im| < b) :
    ‖deriv X z‖ ≤ m+2 := by
  obtain ⟨u,v,pu,_,small,hv⟩ := h
  exact (norm_le_norm_sub_add (deriv X z) (deriv X₀ z)).trans
    (by linarith [(hv z hz).2,a.tangent z (hz.trans_le r)])

theorem Tube.crossing (a : Tube P ρ X Ω b σ m s) (x : Curve X b) (pb : 0 < b)
    (pm : 0 < m) (tan : ∀ t : ℝ, ‖deriv X t‖ ≤ m+2) :
    Crossing (residual P X Ω) ((m+2)*m) := by
  let H (s : ℝ) := (X s).1.re
  have dh (s : ℝ) : HasDerivAt H (deriv X s).1.re s :=
    (show HasDerivAt (fun z => (X z).1) (deriv X s).1 (s:ℂ) from
      (x.hol s (by simpa)).hasDerivAt.fst).real_of_complex
  have hh : Differentiable ℝ H := fun s => (dh s).differentiableAt
  have h1 (s t : ℝ) (ht : s ≤ t) : 1/m*(t-s) ≤ H t - H s :=
    (convex_univ (𝕜 := ℝ)).mul_sub_le_image_sub_of_le_deriv hh.continuous.continuousOn
      hh.differentiableOn (fun u _ => by rw [(dh u).deriv]; exact a.slope _ (by simpa))
      s (mem_univ _) t (mem_univ _) ht
  have h2 (s t : ℝ) : 1/m*‖s-t‖ ≤ |H s-H t| := by
    rw [Real.norm_eq_abs]
    rcases le_total t s with le|le
    · rw [abs_of_nonneg (sub_nonneg.mpr le)]
      exact (h1 t s le).trans (le_abs_self _)
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr le),abs_sub_comm]
    exact (h1 s t le).trans (le_abs_self _)
  have di (s : ℝ) : HasDerivAt (fun u : ℝ => (X u).2) (deriv X s).2 s :=
    (show HasDerivAt (fun z => (X z).2) (deriv X s).2 (s:ℂ) from
      (x.hol s (by simpa)).hasDerivAt.snd).comp_ofReal
  obtain ⟨t,u,hit⟩ := a.meet
  refine ⟨t,?_⟩
  rw [RotationSeries.residual,hit,← Complex.ofReal_add]
  have top : ‖u-(t+Ω)‖ ≤ m * ‖(X u).1 - (X (↑(t+Ω:ℝ))).1‖ := by
    have k := (h2 u (t+Ω)).trans
      (Complex.abs_re_le_norm ((X u).1 - (X (↑(t+Ω:ℝ))).1))
    rw [one_div,inv_mul_le_iff₀ pm] at k
    exact k
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left top (by positivity : 0 ≤ m+2))
  exact (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => (di y).differentiableAt)
    (fun y _ => by rw [(di y).deriv]; exact (norm_snd_le _).trans (tan y))
    (mem_univ _) (mem_univ _)


end NewtonAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
