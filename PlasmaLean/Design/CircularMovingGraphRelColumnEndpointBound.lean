/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEndpointLimit

/-! # One common majorant for the lifted endpoint probes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

namespace Endpoint

variable {T R : ℝ} {φ a b : ℝ → ℝ → ℝ}

def range (T R : ℝ) := Icc 0 T ×ˢ closedBall (0:ℝ) R

theorem compact (T R : ℝ) : IsCompact (range T R) :=
  isCompact_Icc.prod (isCompact_closedBall ..)

theorem indicator_integrable (T R K : ℝ) :
    Integrable ((range T R).indicator (fun _ => K)) (Planar.slab T) := by
  have : IsLocallyFiniteMeasure (Planar.slab T) := by unfold Planar.slab; infer_instance
  exact (integrable_indicator_iff (compact T R).measurableSet).mpr
    (integrableOn_const (compact T R).measure_lt_top.ne)

def Controlled (T R M : ℝ) (φ a b : ℝ → ℝ → ℝ) :=
  ∀ t ∈ Ioo 0 T, ∀ x, (|x| ≤ R → ‖φ t x‖ ≤ M ∧ ‖a t x‖ ≤ M ∧ ‖b t x‖ ≤ M) ∧
    (R < |x| → φ t x = 0 ∧ a t x = 0 ∧ b t x = 0)

theorem controlled (c : Line.Partials φ a b) (k : Line.Window T φ) :
    ∃ R M, 0 ≤ M ∧ Controlled T R M φ a b := by
  obtain ⟨R,h⟩ := k
  obtain ⟨M,j⟩ := (compact T R).exists_bound_of_continuousOn c.cont.continuousOn
  obtain ⟨A,d⟩ := (compact T R).exists_bound_of_continuousOn c.ca.continuousOn
  obtain ⟨B,e⟩ := (compact T R).exists_bound_of_continuousOn c.cb.continuousOn
  refine ⟨R,|M|+|A|+|B|,by positivity,?_⟩
  intro t ht x
  constructor
  · intro hx
    have u : (t,x) ∈ range T R :=
      ⟨Ioo_subset_Icc_self ht,mem_closedBall_zero_iff.mpr hx⟩
    exact ⟨(j _ u).trans (by linarith [le_abs_self M,abs_nonneg A,abs_nonneg B]),
      (d _ u).trans (by linarith [le_abs_self A,abs_nonneg M,abs_nonneg B]),
      (e _ u).trans (by linarith [le_abs_self B,abs_nonneg M,abs_nonneg A])⟩
  intro hx
  have i : (fun s => φ s x) =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using h _ hs _ hx
  have v : φ t =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [continuous_id.abs.continuousAt.eventually (lt_mem_nhds hx)]
      with y hy using h _ (Ioo_subset_Icc_self ht) _ hy
  exact ⟨i.eq_of_nhds,(c.deriv t x).1.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq i),
    (c.deriv t x).2.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq v)⟩

theorem scaled_dom {s M H x t u v w q : ℝ} (p : 0 < T)
    (h : T/2 ≤ s) (ds : s ≤ T) (ht : t ∈ Ioo 0 s) (pm : 0 ≤ M) (ph : 0 ≤ H)
    (j : Controlled T R M φ a b)
    (k : ‖u‖ ≤ H ∧ ‖v‖ ≤ H ∧ ‖w‖ ≤ H ∧ ‖q‖ ≤ H) :
    ‖-(u*(a (T/s*t) x*(T/s)) + v*b (T/s*t) x + w*φ (T/s*t) x)‖ ≤
      (range T R).indicator (fun _ => 4*H*M) (t,x) ∧
    ‖q*φ (T/s*t) x‖ ≤ (range T R).indicator (fun _ => 4*H*M) (t,x) := by
  obtain ⟨_,pr,l,r⟩ := scale p h
  have e : T/s*t ∈ Ioo 0 T :=
    ⟨mul_pos pr ht.1,(mul_lt_mul_of_pos_left ht.2 pr).trans_eq r⟩
  rcases le_or_gt |x| R with m | m
  · have y : (t,x) ∈ range T R :=
      ⟨⟨ht.1.le,ht.2.le.trans ds⟩,mem_closedBall_zero_iff.mpr m⟩
    obtain ⟨i,f,g⟩ := (j _ e x).1 m
    rw [indicator_of_mem y,norm_neg]
    have l' : ‖T/s‖ ≤ 2 := by rwa [Real.norm_of_nonneg pr.le]
    constructor
    · refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      simp only [norm_mul]
      calc
        _ ≤ H*(M*2)+H*M+H*M := by
          gcongr
          exacts [k.1,k.2.1,k.2.2.1]
        _ = _ := by ring
    rw [norm_mul]
    exact (mul_le_mul k.2.2.2 i (norm_nonneg _) ph).trans
      (by nlinarith [mul_nonneg ph pm])
  have y : (t,x) ∉ range T R :=
    fun a => m.not_ge (mem_closedBall_zero_iff.mp a.2)
  obtain ⟨i,f,g⟩ := (j _ e x).2 m
  simp [indicator_of_notMem y,i,f,g]

end Endpoint

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
