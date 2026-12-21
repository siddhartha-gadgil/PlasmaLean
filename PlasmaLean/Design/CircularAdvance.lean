/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStageResidual
public import PlasmaLean.Design.CircularStageDrift
public import PlasmaLean.Design.CircularStageSmooth
public import PlasmaLean.Design.CircularStageLimit

/-! # Closing the smoothed circle iteration from a uniform single-step estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

open Schedule
variable {τ s r δ ε c b : ℝ} {E : Plane → Plane} {k : ℕ} {Y W : ℝ → Plane}
  {ξ h : ℝ → ℝ}

theorem Stage.initial (hd : 1/(k:ℝ) ≤ δ) (hr : r ∈ Icc 2 4)
    {n : ℕ} (sm : SmallError n ε 1 5 E) (small : ε ≤ 1/(k:ℝ)^64) :
    Stage τ s r δ E k 0 0 := by
  refine ⟨fun _ => contDiff_const,fun _ => rfl,?_,by simpa using sub_nonneg.mpr hd,?_,?_,?_⟩
  · intro j _ t; simpa using sub_nonneg.mpr hd
  · intro j t; rw [iteratedDeriv_const_zero,norm_zero]; positivity
  · intro j t
    rw [show drift s (shift τ s r) 0 = 0 by funext t; simp [drift],
      iteratedDeriv_const_zero,norm_zero]
    positivity
  intro t
  have eq : defect τ s (shift τ s r) 0 E (embed r 0) t = s^2 • E (t,r) := by
    ext <;> simp [defect,embed,twistStep,shift]; ring
  have h := (sm.global (t,r) (show r ∈ Icc 1 5 from
    ⟨by linarith [hr.1],by linarith [hr.2]⟩)).2 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero] at h
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg s)]
  exact mul_le_mul_of_nonneg_left (h.le.trans small) (sq_nonneg s)

theorem Estimates.advance (a : Estimates τ s r c E k Y W ξ h b)
    (st : Stage τ s r δ E k Y c) (hk : 2^64 ≤ k) (hd : δ ≤ 1/2) (hr : r ∈ Icc 2 4)
    (hs : s ≠ 0) (sm : SmallError 2 ε 1 5 E) (he : ε ∈ Icc 0 1) (ht : |τ|+ε ≤ (k:ℝ))
    (hc : tailConstant ≤ k) :
    ∃ Z d, Stage τ s r δ E (nextSize k) Z d ∧
      ∀ t, ‖Z t-Y t‖ ≤ 1/(k:ℝ)^2 ∧ |d-c| ≤ 1/(k:ℝ)^2 := by
  have cv := a.vector.smooth.continuous
  have pv := a.vector.period
  have size := filtered_bound hk cv pv a.small
  have res := a.residual_after st hk hd hr sm he ht hc size
  have d := a.frame.drift_bound st hk hd hr hs ht sm a.tangent a.small a.offset a.product
  refine ⟨_,_,st.advance hk hd cv pv a.small d a.offset res,?_⟩
  intro t
  have one : (1:ℝ) ≤ k := by linarith [(growth hk).big]
  rw [Pi.add_apply,add_sub_cancel_left,add_sub_cancel_left]
  have pos : 0 < (k:ℝ)^2 := pow_pos (lt_of_lt_of_le zero_lt_one one) _
  exact ⟨(size t).trans (one_div_le_one_div_of_le pos (pow_le_pow_right₀ one (by norm_num))),
    a.offset.trans (one_div_le_one_div_of_le pos (pow_le_pow_right₀ one (by norm_num)))⟩

/-- The single-step assertion concerns one periodic graph at one
cutoff. No limit or invariant set enters its statement. -/
def StepProblem (τ : ℝ) : Prop :=
  ∃ (δ ε : ℝ) (K : ℕ), 0 < δ ∧ δ ≤ 1/2 ∧ 0 < ε ∧
    ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ r, GoodFrequency τ s r →
      ∀ E : Plane → Plane, SmallError 300 ε 1 5 E →
      ∀ k ≥ K, ∀ Y c, Stage τ s r δ E k Y c → ∃ W ξ h b, Estimates τ s r c E k Y W ξ h b

def GraphBounds (H V : ℝ → ℝ) : Prop :=
  (ContDiff ℝ 17 H ∧ ContDiff ℝ 17 V) ∧
  (∀ x y, |(H x - x) - (H y - y)| ≤ |x-y|/2) ∧ (∀ x, |V x| ≤ 1/2)

def GraphCircleProblem (τ : ℝ) : Prop :=
  ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ r, GoodFrequency τ s r →
    ∀ E : Plane → Plane, SmallError n ε 1 5 E →
      CircleSolutionWith GraphBounds τ s r E

theorem StepProblem.graph_circle (step : StepProblem τ) : GraphCircleProblem τ := by
  obtain ⟨δ,ε,K,hδ,hd,he,steps⟩ := step
  obtain ⟨k,hk⟩ := exists_nat_gt (max (max (K:ℝ) (2^64)) (max (1/δ) (max (|τ|+1) tailConstant)))
  simp only [max_lt_iff] at hk
  obtain ⟨⟨big,large⟩,inv,tw,tail⟩ := hk
  have kg : 2^64 ≤ k := by exact_mod_cast large.le
  have kp := (growth kg).pos
  let e := min ε (min 1 (1/(k:ℝ)^64))
  have ep : 0 < e := by unfold e; positivity
  refine ⟨300,e,ep,?_⟩
  filter_upwards [steps,self_mem_nhdsWithin] with s hstep hs
  intro r hf E sm
  have sm' : SmallError 300 ε 1 5 E :=
    ⟨sm.1,fun x hx => ⟨(sm.2 x hx).1,fun j hj => ((sm.2 x hx).2 j hj).trans_le (min_le_left _ _)⟩⟩
  have sm₂ : SmallError 2 e 1 5 E := by
    refine ⟨sm.1,fun x hx => ⟨(sm.2 x hx).1.of_le ?_,fun j hj => (sm.2 x hx).2 j (by omega)⟩⟩
    norm_num
  have ini := Stage.initial (τ := τ) (s := s) ((div_le_iff₀ kp).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ hδ).mp inv.le)) hf.1 sm
    ((min_le_right _ _).trans (min_le_right _ _))
  apply stage_limit_graph kg hd hf.1 (fun x hx => (sm₂.second x hx).1.continuousAt) ini
  intro l hl Z d hZ
  have le : e ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨_,_,_,_,a⟩ := hstep r hf E sm' l
    ((show K ≤ k by exact_mod_cast big.le).trans hl) Z d hZ
  have hkl : (k:ℝ) ≤ l := by exact_mod_cast hl
  exact a.advance hZ (kg.trans hl) hd hf.1 hs sm₂ ⟨ep.le,le⟩ (by linarith) (tail.le.trans hkl)

def SmoothCircleProblem (τ : ℝ) : Prop :=
  ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ r, GoodFrequency τ s r →
    ∀ E : Plane → Plane, SmallError n ε 1 5 E →
      CircleSolutionWith (fun H V => ContDiff ℝ 17 H ∧ ContDiff ℝ 17 V) τ s r E

theorem StepProblem.smooth_circle (step : StepProblem τ) : SmoothCircleProblem τ := by
  obtain ⟨n,ε,he,solve⟩ := step.graph_circle
  refine ⟨n,ε,he,?_⟩
  filter_upwards [solve] with s sol r hf E sm
  obtain ⟨H,V,b,h,rest⟩ := sol r hf E sm
  exact ⟨H,V,b,h.1,rest⟩

theorem StepProblem.circle (step : StepProblem τ) : CircleProblem τ := by
  obtain ⟨n,ε,he,solve⟩ := step.smooth_circle
  refine ⟨n,ε,he,?_⟩
  filter_upwards [solve] with s sol r hf E sm
  obtain ⟨H,V,b,_,cv,per,pv,vb,eq⟩ := sol r hf E sm
  exact ⟨H,V,b,cv,per,pv,vb,eq⟩

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
