/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! # Exact energy conservation for continuous variational waves -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.EnergyWave
open scoped RealInnerProductSpace Topology
open Set Filter

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem primitive {u : ℝ → X} (cu : ContinuousOn u (Ici 0)) :
    ∃ U : ℝ → X, ∀ t : ℝ, 0 ≤ t → HasDerivAt U (u t) t := by
  let D := fun t : ℝ => u (max t 0)
  have c : Continuous D := cu.comp_continuous
    (continuous_id.max continuous_const) (fun _ => le_max_right _ _)
  refine ⟨fun t => ∫ s in (0 : ℝ)..t, D s, fun t ht => ?_⟩
  have e : D t = u t := by simp [D,max_eq_left ht]
  rw [← e]
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

private theorem constant {G : ℝ → X}
    (dg : ∀ t ∈ Ici 0, HasDerivWithinAt G 0 (Ici 0) t) (t : ℝ) (ht : 0 ≤ t) :
    G t = G 0 := by
  have ft := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := G)
    (f' := fun _ => (0 : X)) ht
    (fun s hs => (dg s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (dg s hs.1.le).mono (fun _ h => hs.1.le.trans (le_of_lt h)))
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at ft
  exact sub_eq_zero.mp ft.symm

omit [CompleteSpace X] in
private theorem shifted {u U : ℝ → X} (du : ∀ t : ℝ, 0 ≤ t → HasDerivAt U (u t) t)
    {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) :
    HasDerivAt (fun s => U (s+h) - U s) (u (t+h) - u t) t := by
  have r := (du _ (add_nonneg ht hh)).scomp t ((hasDerivAt_id' t).add_const h)
  rw [one_smul] at r
  exact r.sub (du _ ht)

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : V →L[ℝ] H) (c : ℝ)

private theorem strong {U : ℝ → V} {W : ℝ → H}
    (d : ∀ t : ℝ, 0 ≤ t → ∃ a b, HasDerivAt U a t ∧ HasDerivAt W b t ∧
      J a = W t ∧ J.adjoint b = -U t + c • J.adjoint (J (U t)))
    (t : ℝ) (ht : 0 ≤ t) :
    ‖W t‖^2 + ‖U t‖^2 - c*‖J (U t)‖^2 = ‖W 0‖^2 + ‖U 0‖^2 - c*‖J (U 0)‖^2 := by
  apply constant (G := fun s => ‖W s‖^2 + ‖U s‖^2 - c*‖J (U s)‖^2) _ t ht
  intro s hs
  obtain ⟨a,b,du,dw,ja,jb⟩ := d s hs
  have r := (dw.norm_sq.add du.norm_sq).sub
    ((J.hasFDerivAt.comp_hasDerivAt s du).norm_sq.const_mul c)
  have z : ⟪W s,b⟫ = -⟪U s,a⟫ + c * ⟪J (U s),J a⟫ := by
    rw [← ja,real_inner_comm,← ContinuousLinearMap.adjoint_inner_left,jb,
      inner_add_left,inner_neg_left,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left]
  rw [Function.comp_apply,z,show 2 * (-⟪U s,a⟫ + c * ⟪J (U s),J a⟫) + 2 * ⟪U s,a⟫ -
      c * (2 * ⟪J (U s),J a⟫) = 0 by ring] at r
  exact r.hasDerivWithinAt

/-- Energy conservation via the difference quotients of time primitives.
Only the two mapped derivatives occur in the hypotheses. -/
theorem conservation {u : ℝ → V} {v : ℝ → H}
    (cu : ContinuousOn u (Ici 0)) (cv : ContinuousOn v (Ici 0))
    (du : ∀ t ∈ Ici 0, HasDerivWithinAt (fun s => J (u s)) (v t) (Ici 0) t)
    (dv : ∀ t ∈ Ici 0, HasDerivWithinAt (fun s => J.adjoint (v s))
      (-u t + c • J.adjoint (J (u t))) (Ici 0) t)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖v t‖^2 + ‖u t‖^2 - c*‖J (u t)‖^2 = ‖v 0‖^2 + ‖u 0‖^2 - c*‖J (u 0)‖^2 := by
  obtain ⟨U,dU⟩ := primitive cu
  obtain ⟨W,dW⟩ := primitive cv
  have e (s : ℝ) (hs : 0 ≤ s) : J (u s) - W s = J (u 0) - W 0 := by
    apply constant (G := fun r => J (u r) - W r) _ s hs
    intro r hr
    have r2 := (du r hr).sub (dW r hr).hasDerivWithinAt
    rw [sub_self] at r2
    exact r2
  let A : V →L[ℝ] V := -ContinuousLinearMap.id ℝ V + c • J.adjoint.comp J
  have f (s : ℝ) (hs : 0 ≤ s) :
      J.adjoint (v s) - A (U s) = J.adjoint (v 0) - A (U 0) := by
    apply constant (G := fun r => J.adjoint (v r) - A (U r)) _ s hs
    intro r hr
    have r1 : HasDerivWithinAt (fun x => J.adjoint (v x)) (A (u r)) (Ici 0) r := dv r hr
    have r2 := r1.sub (A.hasFDerivAt.comp_hasDerivAt r (dU r hr)).hasDerivWithinAt
    rw [sub_self] at r2
    exact r2
  let E := fun (x : V) (y : H) => ‖y‖^2 + ‖x‖^2 - c*‖J x‖^2
  let F := fun s (h : ℝ) => E (h⁻¹ • (U (s+h) - U s)) (h⁻¹ • (W (s+h) - W s))
  have lim (s : ℝ) (hs : 0 ≤ s) : Tendsto (F s) (𝓝[>] 0) (𝓝 (E (u s) (v s))) := by
    have a := (dU s hs).tendsto_slope_zero_right
    have b := (dW s hs).tendsto_slope_zero_right
    exact ((b.norm.pow 2).add (a.norm.pow 2)).sub
      (tendsto_const_nhds.mul ((J.continuous.continuousAt.tendsto.comp a).norm.pow 2))
  apply tendsto_nhds_unique_of_eventuallyEq (lim t ht) (lim 0 le_rfl)
  filter_upwards [self_mem_nhdsWithin] with h hh
  have swapSub {Y : Type} [AddCommGroup Y] {a b x y : Y} (q : a - b = x - y) : a - x = b - y := by
    rw [← sub_eq_zero,sub_sub_sub_comm,q,sub_self]
  have eq : E (U (t+h) - U t) (W (t+h) - W t) = E (U (0+h) - U 0) (W (0+h) - W 0) := by
    apply strong J c (U := fun s => U (s+h) - U s) (W := fun s => W (s+h) - W s) _ t ht
    intro s hs
    have ph : 0 ≤ h := le_of_lt hh
    refine ⟨_,_,shifted dU ph hs,shifted dW ph hs,?_,?_⟩
    · rw [map_sub]
      exact swapSub ((e _ (add_nonneg hs ph)).trans (e _ hs).symm)
    · rw [map_sub]
      have a := swapSub ((f _ (add_nonneg hs ph)).trans (f _ hs).symm)
      rw [← map_sub A] at a
      exact a
  have scale (x : V) (y : H) : E (h⁻¹ • x) (h⁻¹ • y) = ‖h⁻¹‖^2 * E x y := by
    simp only [E,map_smul,norm_smul]
    ring
  unfold F
  rw [scale,scale,eq]

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.EnergyWave
