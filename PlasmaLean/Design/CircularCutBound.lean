/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularProjection
public import PlasmaLean.Design.CircularHighDecay

/-! # Algebraic approximation rates for the circle iteration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

private theorem coordinate_rate (m : ℕ) {f : ℝ → ℝ}
    (cf : ContDiff ℝ (↑(m+2 : ℕ)) f) (pf : Function.Periodic f (2*π)) :
    ∃ M : ℝ, ∀ (N : ℕ) (t : ℝ),
      |f t - (dirichlet N).scalar f t| ≤ M / ((N:ℝ)+1)^m := by
  obtain ⟨c,a,ha,h,eq⟩ := weighted_expansion m cf pf
  rw [funext eq]
  exact ⟨_,fun N t => scalar_error ha h le_rfl N c t⟩

def TailBound (m : ℕ) (M : ℝ) (f : ℝ → Plane) : Prop :=
  ∀ (N : ℕ) (t : ℝ), ‖f t - (dirichlet N).apply f t‖ ≤ M / ((N:ℝ)+1)^m

theorem spectral_rate (m : ℕ) {f : ℝ → Plane}
    (cf : ContDiff ℝ (↑(m+2 : ℕ)) f) (pf : Function.Periodic f (2*π)) :
    ∃ M : ℝ, 0 < M ∧ TailBound m M f := by
  obtain ⟨a,ha⟩ := coordinate_rate m cf.fst (fun t => congrArg Prod.fst (pf t))
  obtain ⟨b,hb⟩ := coordinate_rate m cf.snd (fun t => congrArg Prod.snd (pf t))
  refine ⟨|a|+|b|+1,by positivity,?_⟩
  intro N t
  rw [Kernel.coords _ f cf.continuous,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  constructor
  · exact (ha N t).trans (div_le_div_of_nonneg_right
      (by linarith [le_abs_self a,abs_nonneg b]) (by positivity))
  · exact (hb N t).trans (div_le_div_of_nonneg_right
      (by linarith [le_abs_self b,abs_nonneg a]) (by positivity))

theorem smooth_cut {f : ℝ → Plane} (cf : Continuous f) (pf : Function.Periodic f (2*π))
    (N n : ℕ) : ContDiff ℝ n ((dirichlet N).apply f) ∧
      Function.Periodic ((dirichlet N).apply f) (2*π) := by
  refine ⟨Kernel.smooth cf pf (dirichlet_period N) n (dirichlet_smooth N n),?_⟩
  intro x
  rw [← Kernel.shifted,show (fun t => f (t+2*π)) = f from funext pf]

variable {τ s Ω c b ε : ℝ} {E : Plane → Plane} {X W : ℝ → Plane} {ξ h : ℝ → ℝ}

/-- The tail constants are measured before smoothing. The displayed
linear loss in N comes only from a coarse kernel norm bound. -/
theorem FrameStep.cut_bound (step : FrameStep τ s Ω c E X W ξ h b)
    (sm : SmallError 2 ε 1 5 E) (he : 0 ≤ ε)
    (dx : ∀ t, HasDerivAt X (W t) t)
    (cv : Continuous (correction W ξ h))
    (cl : Continuous (linearPart τ E X (correction W ξ h)))
    (cj : Continuous (tangentError (defect τ s Ω c E X) ξ))
    (old : ∀ t, (X t).2 ∈ Icc 1 5)
    {m : ℕ} {A B C J : ℝ}
    (tr : TailBound m (s^2*A) (defect τ s Ω c E X))
    (tv : TailBound m B (correction W ξ h))
    (tl : TailBound m C (linearPart τ E X (correction W ξ h)))
    (tj : ∀ t, ‖tangentError (defect τ s Ω c E X) ξ t‖ ≤ s^2*J)
    (N : ℕ) {t : ℝ} (new : (X t + (dirichlet N).apply (correction W ξ h) t).2 ∈ Icc 1 5) :
    let v := (dirichlet N).apply (correction W ξ h)
    ‖defect τ s Ω (c+b) E (X+v) t‖ ≤
      s^2 * ((A+(|τ|+ε)*B+C)/((N:ℝ)+1)^m + (1+2*N)*J + ε*‖v t‖^2) := by
  apply (step.smoothing_bound sm dx cv cl cj _ old new).trans
  have v := tv N t
  rw [norm_sub_rev] at v
  have j := (dirichlet N).bound (dirichlet_bound N) tj t
  apply (add_le_add (add_le_add (tr N t) j) (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ |τ|+ε))
      (tl N t)) le_rfl) (sq_nonneg s))).trans_eq
  ring

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
