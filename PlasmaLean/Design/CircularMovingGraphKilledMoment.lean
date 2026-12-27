/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.BiotSavart
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Dependence of an absorbed terminal moment on a voltage parameter -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Set Filter MeasureTheory Fields
open scoped Topology Classical

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def killedMoment (U : Set Space) (h : ℝ) (ψ : Space → V) (p : V → ℝ → Space) (z : V) : V :=
  if ∀ t ∈ Icc 0 h, p z t ∈ U then ψ (p z h) else 0

/-- The only problematic paths touch the boundary, never leave the closure,
and have terminal point in the interior. -/
def RegularPath (U : Set Space) (h : ℝ) (p : ℝ → Space) : Prop :=
  (∀ t ∈ Icc 0 h, p t ∈ U) ∨ (∃ t ∈ Icc 0 h, p t ∉ closure U) ∨ p h ∈ frontier U

variable {U : Set Space} {h : ℝ} {ψ : Space → V}

/-- Survival on a compact time interval is open in the initial phase. -/
theorem survival_open {X : Type*} [TopologicalSpace X] {p : X → ℝ → Space}
    (op : IsOpen U) (cp : ContinuousOn (Function.uncurry p) (univ ×ˢ Icc 0 h)) :
    IsOpen {x | ∀ t ∈ Icc 0 h, p x t ∈ U} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have a := isCompact_Icc.eventually_forall_of_forall_eventually
    (x₀ := x) (K := Icc 0 h) (P := fun w t => t ∈ Icc 0 h → p w t ∈ U)
  refine (a ?_).mono fun w hw t ht => hw t ht ht
  intro t ht
  have b := (cp (x,t) ⟨mem_univ _,ht⟩).eventually (op.eventually_mem (hx t ht))
  exact (eventually_nhdsWithin_iff.mp b).mono fun y hy hyt => hy ⟨mem_univ _,hyt⟩

omit [NormedSpace ℝ V] in
theorem killed_continuousAt {p : V → ℝ → Space} {z : V}
    (op : IsOpen U) (ph : 0 ≤ h)
    (cp : ContinuousOn (Function.uncurry p) (univ ×ˢ Icc 0 h))
    (cψ : Continuous ψ) (van : ∀ y ∈ frontier U, ψ y = 0)
    (reg : RegularPath U h (p z)) : ContinuousAt (killedMoment U h ψ p) z := by
  have ct (t : ℝ) (ht : t ∈ Icc 0 h) : Continuous (fun w => p w t) :=
    cp.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _,ht⟩)
  have ch := (cψ.comp (ct h (right_mem_Icc.mpr ph))).continuousAt (x := z)
  rcases reg with s|⟨t,ht,out⟩|bd
  · have stay : ∀ᶠ w in 𝓝 z, ∀ t ∈ Icc 0 h, p w t ∈ U := by
      exact (survival_open op cp).eventually_mem s
    refine ch.congr ?_
    filter_upwards [stay] with w hw
    exact (ite_eq_left hw).symm
  · have a : ∀ᶠ w in 𝓝 z, p w t ∈ (closure U)ᶜ :=
      (ct t ht).continuousAt.eventually (isClosed_closure.isOpen_compl.eventually_mem out)
    refine (continuousAt_const (y := (0 : V))).congr ?_
    filter_upwards [a] with w hw
    exact (ite_eq_right fun s => hw (subset_closure (s t ht))).symm
  · have e : killedMoment U h ψ p z = 0 := by simp [killedMoment,van _ bd]
    rw [ContinuousAt,e]
    apply squeeze_zero_norm (a := fun w => ‖ψ (p w h)‖)
    · intro w
      unfold killedMoment
      split
      · exact le_rfl
      · simp
    · simpa only [Function.comp_apply,van _ bd,norm_zero] using ch.norm.tendsto

/-- Signed species weights are allowed. The exceptional null set of paths
may depend on the voltage at which continuity is tested. -/
theorem integral_killed_continuous {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : X → V → ℝ → Space} {R : ℝ} {q : X → ℝ}
    (op : IsOpen U) (ph : 0 ≤ h)
    (cp : ∀ᵐ x ∂μ, ContinuousOn (Function.uncurry (p x)) (univ ×ˢ Icc 0 h))
    (cψ : Continuous ψ) (van : ∀ y ∈ frontier U, ψ y = 0)
    (bd : ∀ y ∈ U, ‖ψ y‖ ≤ R) (iq : Integrable q μ)
    (meas : ∀ z, AEStronglyMeasurable (fun x => killedMoment U h ψ (p x) z) μ)
    (reg : ∀ z, ∀ᵐ x ∂μ, RegularPath U h (p x z)) :
    Continuous (fun z => ∫ x, q x • killedMoment U h ψ (p x) z ∂μ) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  refine continuousAt_of_dominated (F := fun w x => q x • killedMoment U h ψ (p x) w)
    (Eventually.of_forall fun w => iq.aestronglyMeasurable.smul (meas w)) ?_
    (iq.norm.mul_const |R|) ?_
  · refine Eventually.of_forall fun w => Eventually.of_forall fun x => ?_
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold killedMoment
    split
    · next s => exact (bd _ (s h (right_mem_Icc.mpr ph))).trans (le_abs_self _)
    · simp
  · filter_upwards [cp,reg z] with x hx hr
    exact continuousAt_const.smul (killed_continuousAt op ph hx cψ van hr)

omit [NormedSpace ℝ V] in
theorem killed_measurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology V]
    {p : X → V → ℝ → Space} {z : V}
    (op : IsOpen U) (ph : 0 ≤ h)
    (cp : ContinuousOn (fun y : X × ℝ => p y.1 z y.2) (univ ×ˢ Icc 0 h))
    (cψ : Continuous ψ) : StronglyMeasurable (fun x => killedMoment U h ψ (p x) z) := by
  have s := survival_open (p := fun x t => p x z t) (h := h) op cp
  have ch : Continuous (fun x => p x z h) :=
    cp.comp_continuous (continuous_id.prodMk continuous_const)
      (fun _ => ⟨mem_univ _,right_mem_Icc.mpr ph⟩)
  exact (cψ.comp ch).stronglyMeasurable.indicator s.measurableSet

/-- A local defining function along a path that is decreasing through zero
gives a strict excursion outside the closure before the end of the step. -/
theorem regular_of_crossing {p : ℝ → Space} (op : IsOpen U)
    (cross : ∀ t ∈ Ico 0 h, p t ∈ frontier U →
      ∃ (g : ℝ → ℝ) (d : ℝ), HasDerivAt g d t ∧ d < 0 ∧ g t = 0 ∧
        ∀ᶠ s in 𝓝[>] t, p s ∈ closure U → 0 ≤ g s) :
    RegularPath U h p := by
  by_cases stay : ∀ t ∈ Icc 0 h, p t ∈ U
  · exact Or.inl stay
  push Not at stay
  obtain ⟨t,ht,out⟩ := stay
  right
  by_cases cl : p t ∈ closure U
  · have fr : p t ∈ frontier U := op.frontier_eq.symm ▸ (show p t ∈ closure U \ U from ⟨cl,out⟩)
    rcases ht.2.eq_or_lt with eq|lt
    · exact Or.inr (eq ▸ fr)
    obtain ⟨g,d,dg,neg,zero,loc⟩ := cross t ⟨ht.1,lt⟩ fr
    have a := (hasDerivAt_iff_tendsto_slope_left_right.mp dg).2.eventually (gt_mem_nhds neg)
    have b : ∀ᶠ s in 𝓝[>] t, t < s := self_mem_nhdsWithin
    have c : ∀ᶠ s in 𝓝[>] t, s < h := eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds lt)
    obtain ⟨s,hs,ts,sh,gs⟩ := (a.and (b.and (c.and loc))).exists
    refine Or.inl ⟨s,⟨ht.1.trans ts.le,sh.le⟩,fun inside => ?_⟩
    have l := (slope_neg_iff_of_le ts.le).mp hs
    rw [zero] at l
    exact (gs inside).not_gt l
  · exact Or.inl ⟨t,ht,cl⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
