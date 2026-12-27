/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWaveZoneCover

/-! # Weak identification of the homogeneous phase density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
open Fields MeasureTheory Set Filter Topology

open Metric Real MaxwellGroup


open scoped RealInnerProductSpace

/-- The local L² statement uses a momentum cap with its own measure.
At a fixed time the limit is only assumed to converge weakly. -/
def WeakTrace (m : Measure Space) (U : Set Space) (b : ℕ → ℝ)
    (D : Space → Space → ℝ) : Prop :=
  let μ := (volume.restrict U).prod m
  ∃ d : ℕ → Lp ℝ 2 μ, ∃ w : Lp ℝ 2 μ, (∀ᵐ z ∂μ, w z = D z.1 z.2) ∧
    (∀ᶠ i in atTop, ‖d i‖ ≤ b i) ∧
    ∀ v, Tendsto (fun i => ⟪d i,v⟫) atTop (𝓝 ⟪w,v⟫)

variable {m : Measure Space} [SFinite m] {U : Set Space} {b : ℕ → ℝ}
  {D : Space → Space → ℝ}

theorem WeakTrace.zero (q : WeakTrace m U b D) (lim : Tendsto b atTop (𝓝 0)) :
    ∀ᵐ x ∂volume.restrict U, ∀ᵐ p ∂m, D x p = 0 := by
  obtain ⟨d,w,e,l,j⟩ := q
  have z : Tendsto (fun i => ‖d i‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) l lim
  have k : Tendsto d atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [dist_zero_right] using z
  have eq : w = 0 := by
    have j₀ := k.inner (𝕜 := ℝ) (tendsto_const_nhds (x := w))
    rw [inner_zero_left] at j₀
    exact inner_self_eq_zero.mp (tendsto_nhds_unique (j w) j₀)
  rw [eq] at e
  refine Measure.ae_ae_of_ae_prod (p := fun z => D z.1 z.2 = 0) ?_
  filter_upwards [e,Lp.coeFn_zero ℝ 2 ((volume.restrict U).prod m)] with x hx jx
  exact hx.symm.trans jx

variable {a : Space} {T R t r : ℝ} {f : ℕ → ℝ → ℝ → ℝ}
  {v₀ : ℕ → State} {G : ℕ → ℝ → State}

theorem Sequence.identify (q : Sequence f v₀ G a T R)
    (k : r < R) (ht : t ∈ Icc 0 T)
    (w : WeakTrace m (ball a (r-t)) (fun i => f i r t) D) :
    ∀ᵐ x ∂volume.restrict (ball a (r-t)), ∀ᵐ p ∂m, D x p = 0 :=
  w.zero ((q.phase k).tendsto_at ht)

end PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
