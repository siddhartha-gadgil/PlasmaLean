/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupLocal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # The Fourier Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

variable {χ d : ℝ → Space → ℝ} {K : ℝ}

def localEnergy (b : Space → ℝ) (u : State) := (inner ℂ (cut b u) u).re

theorem Weight.sign (a : Weight χ d K) (s : ℝ) (u : State) :
    (inner ℂ (cut (d s) u - (mem_grad (a.smooth s) (a.compact s) u).toLp _) u).re ≤ 0 := by
  let z := (mem_grad (a.smooth s) (a.compact s) u).toLp _
  change RCLike.re (inner ℂ (cut (d s) u - z) u) ≤ _
  rw [L2.inner_def,← integral_re (L2.integrable_inner _ _)]
  apply integral_nonpos_of_ae
  filter_upwards [cut_ae (a.dc s) (a.dk s) u,
    (mem_grad (a.smooth s) (a.compact s) u).coeFn_toLp,
    Lp.coeFn_sub (cut (d s) u) z] with x r p h
  rw [h,Pi.sub_apply,r,show z x = _ from p,inner_sub_left,← Complex.coe_smul,inner_smul_left,
    Complex.conj_ofReal]
  change (↑(d s x) * inner ℂ (u x) (u x) - inner ℂ (block _ _) _).re ≤ _
  rw [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,← RCLike.re_to_complex,inner_self_eq_norm_sq]
  have b := (norm_inner_le_norm (𝕜:=ℂ) (block (gradient (χ s) x) (u x)) (u x)).trans
    (mul_le_mul_of_nonneg_right (block_bound _ _) (norm_nonneg _))
  have y := (Complex.abs_re_le_norm (inner ℂ (block (gradient (χ s) x) (u x)) (u x))).trans b
  simp only [Pi.zero_apply]
  have m := (abs_le.mp y).1
  linarith [mul_le_mul_of_nonneg_right (a.causal s x) (sq_nonneg ‖u x‖)]

theorem Weight.decrease (a : Weight χ d K) {u v : State} (h : Graph u v) (s : ℝ) :
    ∃ y : ℝ, HasDerivAt (fun t => localEnergy (χ t) (free t u)) y s ∧ y ≤ 0 := by
  have r := ((a.deriv (h.derivative s)).inner ℂ (h.derivative s))
  have b := h.evolve s
  have e := (cut_graph (a.smooth s) (a.compact s) b).skew_pair b
  rw [inner_add_left] at e
  rw [inner_add_left] at r
  have j := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s r
  refine ⟨_,j,?_⟩
  have y := a.sign s (free s u)
  rw [inner_sub_left] at y
  simp only [Complex.reCLM_apply,Complex.add_re,Complex.sub_re] at y ⊢
  have m := congrArg Complex.re e
  simp only [Complex.add_re,Complex.zero_re] at m
  linarith

theorem cut_cont {b : Space → ℝ} (c : Continuous b) (k : HasCompactSupport b) :
    Continuous (cut b) := by
  obtain ⟨C,h⟩ := k.exists_bound_of_continuous c
  apply LipschitzWith.continuous (K:=C.toNNReal)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (cut b u) (cut b v),cut_ae c k u,cut_ae c k v,
    Lp.coeFn_sub u v] with x i j l r
  rw [i,r,Pi.sub_apply,Pi.sub_apply,j,l,← smul_sub,norm_smul]
  exact mul_le_mul_of_nonneg_right ((h x).trans (Real.le_coe_toNNReal _)) (norm_nonneg _)

theorem Weight.monotone_energy (a : Weight χ d K) (u : State) :
    Antitone (fun t => localEnergy (χ t) (free t u)) := by
  intro s t st
  have m (r : ℝ) : Continuous (fun w => localEnergy (χ r) (free r w)) :=
    Complex.continuous_re.comp
      (((cut_cont (a.smooth r).continuous (a.compact r)).comp (free r).continuous).inner
        (free r).continuous)
  refine (SchwartzMap.denseRange_toLpCLM (μ := (volume : Measure Space))
    (F := Fiber) (p := 2) ENNReal.ofNat_ne_top).induction_on (p:=fun w =>
      localEnergy (χ t) (free t w) ≤ localEnergy (χ s) (free s w)) u
      (isClosed_le (m t) (m s)) ?_
  intro φ
  choose D h b using a.decrease (schwartz_graph φ)
  exact antitone_of_deriv_nonpos (fun r => (h r).differentiableAt)
    (fun r => (h r).deriv.trans_le (b r)) st

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
