/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularResidualBounds
public import PlasmaLean.Design.CircularLogRatio

/-! # Reducing the smoothed step to bounds on the correction and its linear image -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

variable {τ s r δ ε c : ℝ} {E : Plane → Plane} {k : ℕ} {Y : ℝ → Plane}


variable {W : ℝ → Plane} {ξ h : ℝ → ℝ} {b : ℝ}

theorem Stage.tangent_lower (st : Stage τ s r δ E k Y c) (hd : δ ≤ 1/2)
    (dx : ∀ t, HasDerivAt (embed r Y) (W t) t) (t : ℝ) :
    1/2 ≤ (W t).1 := by
  have dy := ((st.smooth 1).differentiable (by simp) t).hasDerivAt
  have eq := (dx t).unique (((hasDerivAt_id' t).prodMk (hasDerivAt_const t r)).add dy)
  have e := (norm_fst_le _).trans (st.low 1 (by norm_num) t)
  rw [iteratedDeriv_one,Real.norm_eq_abs,abs_le] at e
  rw [eq,Prod.fst_add]
  change 1/2 ≤ 1 + _
  linarith [e.1,show (0:ℝ) ≤ 1/k by positivity]

theorem Stage.tangential_size (st : Stage τ s r δ E k Y c) (hd : δ ≤ 1/2)
    (dx : ∀ t, HasDerivAt (embed r Y) (W t) t) (t : ℝ) :
    |ξ t| ≤ 2*‖correction W ξ h t‖ := by
  have e := norm_fst_le (correction W ξ h t)
  simp only [correction,up,Prod.fst_add,Prod.smul_fst,smul_eq_mul,mul_zero,add_zero,
    Real.norm_eq_abs,abs_mul] at e
  have pos := st.tangent_lower hd dx t
  rw [abs_of_pos (by linarith : 0 < (W t).1)] at e
  change |ξ t| * (W t).1 ≤ ‖correction W ξ h t‖ at e
  nlinarith [abs_nonneg (ξ t)]

theorem Stage.tangential_continuous (st : Stage τ s r δ E k Y c) (hd : δ ≤ 1/2)
    (dx : ∀ t, HasDerivAt (embed r Y) (W t) t) (cv : Continuous (correction W ξ h)) :
    Continuous ξ := by
  have cw : Continuous W := by
    rw [show W = deriv (embed r Y) from funext fun t => (dx t).deriv.symm]
    exact (st.embed_smooth 1).continuous_deriv (by simp)
  have pos (t : ℝ) : (W t).1 ≠ 0 := by linarith [st.tangent_lower hd dx t]
  convert cv.fst.div cw.fst pos using 1
  funext t
  simp [correction,up,pos t]

structure CorrectionBounds (τ s r c : ℝ) (E : Plane → Plane) (k : ℕ)
    (Y W : ℝ → Plane) (ξ h : ℝ → ℝ) (b : ℝ) : Prop where
  tangent : ∀ t, HasDerivAt (embed r Y) (W t) t
  frame : FrameStep τ s (shift τ s r) c E (embed r Y) W ξ h b
  small : ∀ t, ‖correction W ξ h t‖ ≤ 1/(k:ℝ)^52
  offset : |b| ≤ 1/(k:ℝ)^52
  vector : Controlled ((k:ℝ)^276) (correction W ξ h)
  linear : Controlled ((k:ℝ)^276) (linearPart τ E (embed r Y) (correction W ξ h))

theorem correction_suffices (τ : ℝ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ {s r δ ε c : ℝ} {E : Plane → Plane} {Y W : ℝ → Plane}
      {ξ h : ℝ → ℝ} {b : ℝ},
      Stage τ s r δ E k Y c → δ ≤ 1/2 → r ∈ Icc 2 4 → s ≠ 0 →
      SmallError 300 ε 1 5 E → ε ≤ 1 →
      CorrectionBounds τ s r c E k Y W ξ h b → Estimates τ s r c E k Y W ξ h b := by
  obtain ⟨K,hK⟩ := residual_bounds τ
  refine ⟨max K 2,?_⟩
  intro k hk s r δ ε c E Y W ξ h b st hd hr hs sm he a
  obtain ⟨big,hk₂⟩ := max_le_iff.mp hk
  have kg : (2:ℝ) ≤ k := by exact_mod_cast hk₂
  obtain ⟨_,low,res⟩ := hK k big st hd hr hs sm he
  refine ⟨a.tangent,a.frame,a.small,a.offset,res,a.vector,a.linear,?_,?_⟩
  · exact (st.tangential_continuous hd a.tangent a.vector.smooth.continuous).smul
      (res.smooth.continuous_deriv (by norm_num))
  intro t
  have e := low 1 (by norm_num) t
  rw [iteratedDeriv_one] at e
  have eq : defect τ s (shift τ s r) c E (embed r Y) = s^2 • rescaledDefect τ s r c E Y :=
    funext (defect_eq_scaled hs)
  have cf : ContDiff ℝ (↑(1:ℕ)) (rescaledDefect τ s r c E Y) :=
    (st.regular hd hr sm).1.of_le (by norm_num)
  have de := iteratedDeriv_const_smul (cf.contDiffAt (x := t)) (s^2)
  rw [iteratedDeriv_one,iteratedDeriv_one] at de
  rw [tangentError,eq,de,norm_smul,Real.norm_eq_abs,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg s)]
  have u : |ξ t| ≤ 2*(1/(k:ℝ)^52) :=
    (st.tangential_size hd a.tangent t).trans (by gcongr; exact a.small t)
  refine (mul_le_mul u (mul_le_mul_of_nonneg_left e (sq_nonneg s)) (by positivity)
    (by positivity)).trans ?_
  have kp : (0:ℝ) < k := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right kg (sq_nonneg s)]

/-- The solver now only owes estimates on its own outputs. -/
def CorrectionProblem (τ : ℝ) : Prop :=
  ∃ (δ ε : ℝ) (K : ℕ), 0 < δ ∧ δ ≤ 1/2 ∧ 0 < ε ∧
    ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ r, GoodFrequency τ s r →
      ∀ E : Plane → Plane, SmallError 300 ε 1 5 E →
      ∀ k ≥ K, ∀ Y c, Stage τ s r δ E k Y c →
        ∃ W ξ h b, CorrectionBounds τ s r c E k Y W ξ h b

theorem CorrectionProblem.step (cor : CorrectionProblem τ) : StepProblem τ := by
  obtain ⟨δ,ε,K,hδ,hd,he,hc⟩ := cor
  obtain ⟨N,hN⟩ := correction_suffices τ
  refine ⟨δ,min ε 1,max K N,hδ,hd,by positivity,?_⟩
  filter_upwards [hc,self_mem_nhdsWithin] with s hstep hs
  intro r hf E sm k hk Y c st
  have sm' : SmallError 300 ε 1 5 E :=
    ⟨sm.1,fun x hx => ⟨(sm.2 x hx).1,fun j hj => ((sm.2 x hx).2 j hj).trans_le (min_le_left _ _)⟩⟩
  obtain ⟨big,large⟩ := max_le_iff.mp hk
  obtain ⟨W,ξ,h,b,a⟩ := hstep r hf E sm' k big Y c st
  exact ⟨W,ξ,h,b,hN k large st hd hf.1 hs sm (min_le_right _ _) a⟩

theorem CorrectionProblem.circle (cor : CorrectionProblem τ) : CircleProblem τ :=
  cor.step.circle

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
