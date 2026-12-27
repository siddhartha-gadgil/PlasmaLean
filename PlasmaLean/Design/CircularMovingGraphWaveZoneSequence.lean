/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWaveZoneCoupled

/-! # Simultaneous local convergence of phase and field on each strict subcone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
open Fields MeasureTheory Set Filter Topology

open Metric Real MaxwellGroup


variable {a : Space} {R r t : ℝ} {u v w : State} {g : ℝ → State}

variable {T K A : ℝ} {f : ℕ → ℝ → ℝ → ℝ} {G : ℕ → ℝ → State} {h e : ℕ → ℝ}
  {v₀ : ℕ → State}

/-- No convergence of the fields is assumed. A bound on phase and
localized source estimates suffice. Constants are independent of i. -/
structure Sequence (f : ℕ → ℝ → ℝ → ℝ) (v₀ : ℕ → State) (G : ℕ → ℝ → State)
    (a : Space) (T R : ℝ) : Prop where
  comparison : ∃ h e : ℕ → ℝ, ∃ K A : ℝ, Tendsto h atTop (𝓝 0) ∧
    Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, Coupled (f i) (v₀ i) (G i) a T R (h i) K A (e i)

namespace Sequence
variable (q : Sequence f v₀ G a T R)
include q

theorem small (m : r < R) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc 0 T,
      f i r t ∈ Ico 0 ε ∧ gap (v₀ i) (G i) a r t < ε := by
  obtain ⟨h,e,K,A,y,z,d⟩ := q.comparison
  have b := Estimate.uniform (D := fun i => joint (f i) (v₀ i) (G i) a)
    (d.mono (fun _ c => c.estimate)) y z m p
  filter_upwards [b,d] with i bi di
  intro s hs
  have pos := (di.range r (m.le.trans (le_add_of_nonneg_right zero_le_one)) s hs).1
  exact ⟨⟨pos,lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg _)) (bi s hs)⟩,
    lt_of_le_of_lt (le_add_of_nonneg_left pos) (bi s hs)⟩

theorem phase (m : r < R) :
    TendstoUniformlyOn (fun i t => f i r t) (fun _ => 0) atTop (Icc 0 T) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε p
  filter_upwards [q.small m p] with i hi
  intro t ht
  simpa only [dist_zero_left,Real.norm_of_nonneg (hi t ht).1.1] using (hi t ht).1.2

theorem field (m : r < R) :
    TendstoUniformlyOn
      (fun i t => localization a (r-t) (forced (v₀ i) (G i) t - v₀ i))
      (fun _ => 0) atTop (Icc 0 T) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε p
  filter_upwards [q.small m p] with i hi
  intro t ht
  simpa only [dist_zero_left,gap] using (hi t ht).2

end Sequence

end PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
