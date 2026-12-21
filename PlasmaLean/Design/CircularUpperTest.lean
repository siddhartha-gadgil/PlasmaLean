/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureAE
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # Differential bounds at upper and lower contacts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology


open Fields Forms Contract
open scoped RealInnerProductSpace

variable {A : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] Space)} {F G : ℝ × ℝ → ℝ} {q : ℝ × ℝ}

theorem dominated_lower (ca : Continuous A) (h : Dominated A F)
    (dg : DifferentiableAt ℝ G q) (touch : G q = F q)
    (below : ∀ᶠ x in 𝓝 q, G x ≤ F x) (v : ℝ × ℝ) :
    fderiv ℝ G q v ≤ ‖A q v‖ := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro M hm
  have c : Continuous (fun z => ‖A z v‖) := (ca.clm_apply continuous_const).norm
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (c.continuousAt.preimage_mem_nhds (gt_mem_nhds hm))
  have tend : Tendsto (fun t : ℝ => q + t • v) (𝓝[>] 0) (𝓝 q) := by
    have ct : ContinuousAt (fun t : ℝ => q + t • v) 0 := by fun_prop
    simpa using ct.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  apply le_of_tendsto (dg.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,tend.eventually (Metric.ball_mem_nhds q hr),
    tend.eventually below] with t ht hq hb
  have pt : 0 < t := ht
  rw [smul_eq_mul,inv_mul_le_iff₀ pt]
  apply (sub_le_sub hb touch.ge).trans
  apply h
  intro z hz
  have hz' : ‖A z v‖ < M := sub ((convex_ball q r).segment_subset (Metric.mem_ball_self hr) hq hz)
  rw [add_sub_cancel_left,map_smul,norm_smul,Real.norm_of_nonneg pt.le]
  exact mul_le_mul_of_nonneg_left hz'.le pt.le

theorem dominated_upper (ca : Continuous A) (h : Dominated A F)
    (dg : DifferentiableAt ℝ G q) (touch : G q = F q)
    (above : ∀ᶠ x in 𝓝 q, F x ≤ G x) (v : ℝ × ℝ) :
    fderiv ℝ G q v ≤ ‖A q v‖ := by
  have hn : Dominated A (-F) := by
    intro x y M b
    simp only [Pi.neg_apply,neg_sub_neg]
    apply h
    intro z hz
    rw [segment_symm] at hz
    rw [← neg_sub y x,map_neg,norm_neg]
    exact b z hz
  have dn : DifferentiableAt ℝ (-G) q := dg.neg
  have tn : (-G) q = (-F) q := congrArg Neg.neg touch
  have bn : ∀ᶠ x in 𝓝 q, (-G) x ≤ (-F) x := above.mono fun _ hx => neg_le_neg hx
  have e : fderiv ℝ (-G) q = -(fderiv ℝ G q) := dg.hasFDerivAt.neg.fderiv
  simpa [e] using dominated_lower ca hn dn tn bn (-v)

end PlasmaLean.Circular.Construction.Flow
