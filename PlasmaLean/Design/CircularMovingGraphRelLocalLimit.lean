/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelLocalEnvelope

/-! # Strong local convergence of bilinear rates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

variable {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {μ ν : Measure Space} {M : ℝ} {k : Space × Space → ℝ}

/-- Swap the incident variables while preserving the physical observable. -/
theorem count_flip [SFinite μ] [SFinite ν] (k : Space × Space → ℝ) (f g : Space → ℝ) :
    count μ ν k f g = count ν μ (k ∘ Prod.swap) g f := by
  rw [count,count,← integral_prod_swap]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [pairDensity,Function.comp_apply,Prod.fst_swap,Prod.snd_swap]
  ring

/-- A uniform hazard error controls the count error after integration
against any population of bounded local mass. -/
theorem PairTest.count_section [SFinite μ] [SFinite ν] (h : PairTest k)
    {f g g' : Space → ℝ} (i : Integrable f μ) (b : normOne μ f ≤ M)
    (j : Integrable g ν) (j' : Integrable g' ν)
    {D : ℝ} (d : ∀ p, ‖hazard ν k g p - hazard ν k g' p‖ ≤ D) :
    ‖count μ ν k f g - count μ ν k f g'‖ ≤ D*M := by
  obtain ⟨_,r⟩ := h.bounded
  have a := r.removal_integrable i j
  have a' := r.removal_integrable i j'
  rw [← (r.removal_count i j).1,← (r.removal_count i j').1,← integral_sub a a']
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b ((norm_nonneg _).trans (d 0)))
  rw [normOne,← integral_const_mul]
  refine integral_mono (a.sub a').norm (i.norm.const_mul D) ?_
  intro p
  simp only [removal,← mul_sub,norm_mul]
  rw [mul_comm D]
  exact mul_le_mul_of_nonneg_left (d p) (norm_nonneg _)

variable {f g : X → Space → ℝ} {u v : ℕ → X → Space → ℝ}

/-- The local product limit from compact momentum averages. This is a
strong L¹ conclusion on the base region, with no pointwise convergence
of the phase densities required. -/
theorem StrongMoments.pair [IsFiniteMeasure σ] [SFinite μ] [SFinite ν]
    (r : StrongMoments σ μ u f) (s : StrongMoments σ ν v g)
    (a : ∀ n, Phase σ μ M (u n)) (b : ∀ n, Phase σ ν M (v n))
    (i : Phase σ μ M f) (j : Phase σ ν M g) (pm : 0 ≤ M) (h : PairTest k) :
    Tendsto (fun n => normOne σ
      (localCount μ ν k (u n) (v n) - localCount μ ν k f g)) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun _ y => Eventually.of_forall (fun _ => y.trans_le
    (integral_nonneg fun _ => norm_nonneg _)),?_⟩
  intro ε pe
  let δ := ε / (2 * (M+1))
  have pd : 0 < δ := by unfold δ; positivity
  have small : (δ + δ) * M < ε := by
    have t : δ * (2 * (M+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [t,pd]
  filter_upwards [r.hazard_envelope a i h.flip pd,s.hazard_envelope b j h pd]
    with n left right
  obtain ⟨D,id,sd,bd⟩ := left
  obtain ⟨E,ie,se,be⟩ := right
  have l := ((a n).count_integrable (b n) h).sub (i.count_integrable j h)
  refine lt_of_le_of_lt (integral_mono_ae l.norm ((id.add ie).mul_const M) ?_) ?_
  · filter_upwards [bd,be,(a n).box,(b n).box,i.box,j.box] with x d e an bn fi gj
    have A := h.count_section an.1 an.2 bn.1 gj.1 e
    have B := h.flip.count_section gj.1 gj.2 an.1 fi.1 d
    rw [← count_flip,← count_flip] at B
    simp only [Pi.sub_apply,Pi.add_apply,localCount]
    rw [← dist_eq_norm,add_comm (D x),add_mul]
    rw [← dist_eq_norm] at A B
    exact (dist_triangle _ (count μ ν k (u n x) (g x)) _).trans (add_le_add A B)
  · rw [integral_mul_const]
    simp only [Pi.add_apply,integral_add id ie]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (add_le_add sd.le se.le) pm) small

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
