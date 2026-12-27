/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothCurrentTime
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothReal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Local convergence of actual observations from bounded converging currents -/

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


variable {τ : ℕ → ℝ} {p₀ : ∀ n, 0 ≤ τ n}
variable {K : ℕ → Kernel} {h : ℕ → ℝ} {c : ℕ → Space}
    {Y : ℕ → State} {F : ∀ n, History (τ n) → Currents (τ n)} {w : ∀ n, History (τ n)}
    {Z : ℕ → ℝ → State} {J : ℝ → State} {V : State} {a : Space} {R : ℝ}

theorem sampled_of_ae {j : ℝ → Space → Fiber} {C : ℝ} (x : ∀ n, (K n).Solution (p₀ n) (Y n) (F n) (w n))
    (pt : 0 ≤ T) (s : ∀ᶠ n in atTop, T ≤ τ n)
    (m : ∀ n, (K n).UnitAt (h n)) (d : Tendsto h atTop (𝓝 0))
    (i : Tendsto (fun n => localization a (R+1+T) (moved (-c n) (Y n))) atTop
      (𝓝 (localization a (R+1+T) V)))

    (b : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y, y ∈ ball a (R+1+T+1) →
      ‖F n (w n) (projIcc 0 (τ n) (p₀ n) t) (c n+y)‖ ≤ C)
    (v : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y, y ∈ ball a (R+1+T+1) →
      Tendsto (fun n => F n (w n) (projIcc 0 (τ n) (p₀ n) t) (c n+y)) atTop (𝓝 (j t y))) :
    ∃ J : ℝ → State, IntegrableOn J (Ioc 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), ⇑(J t) =ᵐ[volume] (ball a (R+1+T+1)).indicator (j t)) ∧
    ∃ W : ℕ → ℝ → State,
      (∀ n t, ∀ᵐ y, W n t y = (K n).observe (extend (p₀ n) (w n) t) (c n+y)) ∧
      TendstoUniformlyOn (fun n t => localization a R (W n t))
        (fun t => localization a R (forced V (fun s => -J s) t)) atTop (Icc 0 T) := by

  let U n t := relocated (-c n) (F n (w n) (projIcc 0 (τ n) (p₀ n) t))
  let ρ := R+1+T+1
  have u n : Continuous (U n) :=
    (relocated (-c n)).continuous.comp ((F n (w n)).continuous.comp continuous_projIcc)
  have eq n t : ∀ᵐ y, U n t y = F n (w n) (projIcc 0 (τ n) (p₀ n) t) (c n+y) := by
    filter_upwards [relocated_ae (-c n) (F n (w n) (projIcc 0 (τ n) (p₀ n) t))] with y e
    simpa only [sub_neg_eq_add,add_comm y] using e
  have h n : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y, y ∈ ball a ρ → ‖U n t y‖ ≤ C := by
    filter_upwards [b n] with t b₀
    filter_upwards [eq n t,b₀] with y g l r
    rw [g]
    exact l r
  have l : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y, y ∈ ball a ρ →
      Tendsto (fun n => U n t y) atTop (𝓝 (j t y)) := by
    filter_upwards [v] with t g
    filter_upwards [g,ae_all_iff.mpr (fun n => eq n t)] with y i w r
    exact (i r).congr' (Eventually.of_forall fun n => (w n).symm)

  obtain ⟨J,q,f,g,e⟩ := Current.time_limit a ρ C
    (fun n => (u n).aestronglyMeasurable) h l
  refine ⟨J,q,f,sampled_limit x pt s m d i q g ?_ e⟩
  intro n
  filter_upwards [h n] with t z
  filter_upwards [eq n t,Current.state_eq a ρ C z] with y r w hy
  exact r.symm.trans (w hy)

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
