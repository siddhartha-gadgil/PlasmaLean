/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumAll
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
public import TauCeti.Analysis.Convex.Uniform.Basic
public import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

variable {Ω : Type} [MeasurableSpace Ω] {σ : Measure Ω} [IsFiniteMeasure σ]

omit [IsFiniteMeasure σ] in
theorem weak_interval (g : Lp ℝ 2 σ) (u : ℕ → Lp ℝ 2 σ)
    (b : ∀ n, u n ∈ Icc 0 g) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∃ f ∈ Icc 0 g,
      ∀ w : Lp ℝ 2 σ, Tendsto (fun n => ⟪w,u (z n)⟫) atTop (𝓝 ⟪w,f⟫) := by
  have k : Bornology.IsBounded (Icc 0 g) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨1*‖g‖,fun y hy => Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
    filter_upwards [(Lp.coeFn_nonneg y).mpr hy.1,(Lp.coeFn_le y g).mpr hy.2] with x a d
    rw [Real.norm_of_nonneg a,one_mul]
    exact d.trans (le_abs_self _)
  have v : Convex ℝ (Icc 0 g) := by
    intro x hx y hy a b ha hb e
    rw [mem_Icc,← Lp.coeFn_nonneg,← Lp.coeFn_le]
    constructor
    all_goals
      filter_upwards [Lp.coeFn_add (a • x) (b • y),Lp.coeFn_smul a x,Lp.coeFn_smul b y,
        (Lp.coeFn_nonneg _).mpr hx.1,(Lp.coeFn_nonneg _).mpr hy.1,
        (Lp.coeFn_le _ _).mpr hx.2,(Lp.coeFn_le _ _).mpr hy.2] with z h l j k u s w
      simp only [h,Pi.add_apply,l,j,Pi.smul_apply]
      have r := convex_Icc (𝕜:=ℝ) 0 (g z) (show x z ∈ Icc 0 (g z) from ⟨k,s⟩)
        (show y z ∈ Icc 0 (g z) from ⟨u,w⟩) ha hb e
      first | exact r.1 | exact r.2
  have cp := TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
    (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (𝕜:=ℝ))
    isClosed_Icc v k
  obtain ⟨_,⟨f,hf,rfl⟩,z,hz,e⟩ := TauCeti.isSeqCompact_toWeakSpace_of_isCompact cp
    (x:=fun n => toWeakSpace ℝ _ (u n)) (fun n => mem_image_of_mem _ (b n))
  refine ⟨z,hz,f,hf,fun w => ?_⟩
  exact ((LinearMap.IsWeak.continuous_eval (WeakBilin.pairing (topDualPairing ℝ (Lp ℝ 2 σ)).flip)
    (innerSL ℝ w)).tendsto _).comp e

theorem weak_density {C : ℝ} (u : ℕ → Ω → ℝ) (m : ∀ n, Measurable (u n))
    (b : ∀ n, ∀ᵐ x ∂σ, u n x ∈ Icc 0 C) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∃ f : Ω → ℝ, Measurable f ∧ (∀ᵐ x ∂σ, f x ∈ Icc 0 C) ∧
      ∀ w : Ω → ℝ, MemLp w 2 σ →
        Tendsto (fun n => ∫ x, w x * u (z n) x ∂σ) atTop (𝓝 (∫ x, w x * f x ∂σ)) := by
  have a (n) : MemLp (u n) 2 σ :=
    MemLp.of_bound (m n).aestronglyMeasurable C ((b n).mono fun _ h => by
      rw [Real.norm_of_nonneg h.1];exact h.2)
  have d : MemLp (fun _ => C) 2 σ := memLp_const _
  have j (n) : (a n).toLp _ ∈ Icc 0 (d.toLp _) := by
    constructor
    · apply (Lp.coeFn_nonneg _).mp
      filter_upwards [(a n).coeFn_toLp,b n] with x h e
      exact h.symm ▸ e.1
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [(a n).coeFn_toLp,d.coeFn_toLp,b n] with x h l e
    rw [h,l]
    exact e.2
  obtain ⟨z,hz,f,hf,t⟩ := weak_interval _ _ j
  refine ⟨z,hz,f,(Lp.stronglyMeasurable f).measurable,?_,?_⟩
  · filter_upwards [(Lp.coeFn_nonneg f).mpr hf.1,(Lp.coeFn_le f _).mpr hf.2,d.coeFn_toLp]
      with x a l h
    exact ⟨a,l.trans_eq h⟩
  intro w hw
  have eq (v : Lp ℝ 2 σ) (g : Ω → ℝ) (h : ⇑v =ᵐ[σ] g) :
      ⟪hw.toLp _,v⟫ = ∫ x, w x * g x ∂σ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp,h] with x b e
    simp [b,e,mul_comm]
  have r := t (hw.toLp _)
  simp_rw [fun n => eq _ _ (a n).coeFn_toLp,eq f _ EventuallyEq.rfl] at r
  exact r

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
