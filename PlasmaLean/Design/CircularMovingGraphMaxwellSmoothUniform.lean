/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothCenter
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothReal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Strong convergence of the actual sampled field histories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff



open Metric
open scoped ENNReal



namespace Kernel

variable {S T : ℝ} {p : 0 ≤ S} {k : Kernel}
    {U : State} {A : History S → Currents S} {u : History S}


theorem uniform_blend {K : ℕ → Kernel} {h : ℕ → ℝ} {a : Space} {R : ℝ}
    {V : ℝ → State} {W : ℕ → ℝ → State}
    (m : ∀ n, (K n).UnitAt (h n)) (d : Tendsto h atTop (𝓝 0))
    (c : ContinuousOn (fun t => localization a (R+1) (V t)) (Icc 0 T))
    (u : TendstoUniformlyOn (fun n t => localization a (R+1) (W n t))
      (fun t => localization a (R+1) (V t)) atTop (Icc 0 T)) :
    TendstoUniformlyOn (fun n t => localization a R ((K n).blend (W n t)))
      (fun t => localization a R (V t)) atTop (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff] at u ⊢
  intro ε pε
  by_contra! f
  obtain ⟨n,b,g⟩ := extraction_of_frequently_atTop f
  choose t ht he using g
  obtain ⟨y,hy,z,e,l⟩ := isCompact_Icc.tendsto_subseq (fun i => ht i)
  have l' : Tendsto (t ∘ z) atTop (𝓝[Icc 0 T] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨l,Eventually.of_forall fun i => ht (z i)⟩
  have q := (c y hy).tendsto.comp l'
  have j := b.comp e

  have r : Tendsto (fun i => localization a (R+1) (W (n (z i)) (t (z i)))) atTop
      (𝓝 (localization a (R+1) (V y))) := by
    apply Metric.tendsto_nhds.mpr
    intro δ pd
    filter_upwards [j.tendsto_atTop.eventually (u (δ/2) (half_pos pd)),
      Metric.tendsto_nhds.mp q (δ/2) (half_pos pd)] with i a₁ a₂
    exact lt_of_le_of_lt (dist_triangle _ (localization a (R+1) (V (t (z i)))) _)
      ((add_lt_add ((dist_comm ..).trans_lt (a₁ _ (ht (z i)))) a₂).trans_eq (add_halves δ))
  have k := local_tendsto (k:=K ∘ n ∘ z) (fun i => m (n (z i))) (d.comp j.tendsto_atTop) r
  have v := ((localization a R).continuous.tendsto _).comp q
  simp only [Function.comp_def,local_nested] at v
  have l₀ := v.dist k
  rw [dist_self] at l₀
  obtain ⟨i,g⟩ := (l₀.eventually (gt_mem_nhds pε)).exists
  exact (he (z i)).not_gt g

variable {τ : ℕ → ℝ} {p₀ : ∀ n, 0 ≤ τ n}
variable {K : ℕ → Kernel} {h : ℕ → ℝ} {c : ℕ → Space}
    {Y : ℕ → State} {F : ∀ n, History (τ n) → Currents (τ n)} {w : ∀ n, History (τ n)}
    {Z : ℕ → ℝ → State} {J : ℝ → State} {V : State} {a : Space} {R : ℝ}

theorem sampled_limit (x : ∀ n, (K n).Solution (p₀ n) (Y n) (F n) (w n))
    (pt : 0 ≤ T) (s : ∀ᶠ n in atTop, T ≤ τ n)
    (m : ∀ n, (K n).UnitAt (h n)) (d : Tendsto h atTop (𝓝 0))
    (i : Tendsto (fun n => localization a (R+1+T) (moved (-c n) (Y n))) atTop
      (𝓝 (localization a (R+1+T) V)))
    (q : IntegrableOn J (Ioc 0 T))
    (l : ∀ n, IntegrableOn (fun t => ‖Z n t - J t‖) (Ioc 0 T))
    (r : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y, y ∈ ball a (R+1+T+1) →
      F n (w n) (projIcc 0 (τ n) (p₀ n) t) (c n+y) = Z n t y)
    (e : Tendsto (fun n => ∫ t in Ioc 0 T, ‖Z n t - J t‖) atTop (𝓝 0)) :

    ∃ W : ℕ → ℝ → State,
      (∀ n t, ∀ᵐ y, W n t y = (K n).observe (extend (p₀ n) (w n) t) (c n+y)) ∧
      TendstoUniformlyOn (fun n t => localization a R (W n t))
        (fun t => localization a R (forced V (fun s => -J s) t)) atTop (Icc 0 T) := by
  let W := fun n t => moved (-c n) (extend (p₀ n) (w n) t)
  have u := centered_limit (R:=R+1) x pt s m d i q l r e
  refine ⟨fun n t => (K n).blend (W n t),?_,uniform_blend m d ?_ u⟩
  · intro n t
    filter_upwards [(K n).blend_observe (W n t)] with y z
    simpa only [W,moved_observe,sub_neg_eq_add,add_comm y] using z
  apply u.continuousOn
  refine (Eventually.of_forall (fun n => ?_)).frequently
  exact ((localization a (R+1)).continuous.comp
    ((slide (-c n)).continuous.comp (extend_cont (p₀ n) (w n)))).continuousOn

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
