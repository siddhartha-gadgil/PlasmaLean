/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceChain

/-! # Renormalizing mild L¹ solutions along characteristics -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

theorem Entropy.chain (b : Entropy) {y : ℝ → Total} {v : Total} {t : ℝ}
    (d : HasDerivAt y v t) : HasDerivAt (fun s => b.lift (y s)) (b.term (y t) v) t := by
  have l := b.line (y t) v t
  rw [hasDerivAt_iff_tendsto_slope] at *
  apply l.congr_dist
  have g := tendsto_iff_norm_sub_tendsto_zero.mp d
  have q := g.const_mul (b.C:ℝ)
  rw [mul_zero] at q
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ q
  filter_upwards [self_mem_nhdsWithin] with s hs
  have e : s-t ≠ 0 := sub_ne_zero.mpr hs
  simp only [dist_eq_norm,slope_def_module,sub_self,zero_smul,add_zero]
  rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul]
  refine (mul_le_mul_of_nonneg_left (b.lip.norm_compLp_sub_le b.zero _ _)
    (norm_nonneg _)).trans_eq ?_
  rw [show (s-t)⁻¹ • (y s-y t) - v = (s-t)⁻¹ • (y s - (y t + (s-t) • v)) by
    rw [← sub_sub,smul_sub _ (y s-y t),inv_smul_smul₀ e],norm_smul,norm_sub_rev]
  ring

theorem pull_path {t ρ T : ℝ} {F : ℝ → Total → Total} {K : ℝ≥0} {x₀ : Total} {f : ℝ → Total}
    {U : ℝ → ℝ → Total →ₗᵢ[ℝ] Total} (r : Streaming U) (g : Gain F K T)
    (a : Solves U ρ F x₀ T f) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => U s 0 (f s)) (U t 0 (F t (f t) - ρ • f t)) t := by
  have esc (s : ℝ) (x : Total) : Real.exp (-ρ*s) • carry U ρ s 0 x = U s 0 x := by
    rw [carried,smul_smul,WaveZone.survival,← Real.exp_add,sub_zero,neg_mul,neg_add_cancel,
      Real.exp_zero,one_smul]
  have b := (((hasDerivAt_id' t).const_mul (-ρ)).exp).smul (evolution_deriv r g a ht)
  rw [esc,mul_one,mul_comm (Real.exp _),mul_smul,esc,neg_smul,← sub_eq_add_neg,← map_smul,
    ← map_sub] at b
  exact b.congr_of_eventuallyEq (Eventually.of_forall fun s => (esc s _).symm)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
