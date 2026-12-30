/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageScale

/-! # Common constants for the oscillatory test and its generator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Rel.Mild Mild.Pulse.Spatial Cuts
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open scoped Classical Interval
open Bath.Burn.Retain

namespace Orbit.Magnetic.Passage

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
    {u v : Jet Phase} {z : Book} {g : Phase → ℝ} {h χ : Space → ℝ} {C : ℝ}
open Resolved.Maximal


variable {B : Space → Space} {k : Collar B} {m : Mask k} {r : Patch k U}
    {ℓ V t a M L : ℝ} {s : Phase}

open Rapid

theorem patch_deriv (r : Patch k U) :
    ∃ M > (0:ℝ), ∀ ℓ ≥ (1:ℝ), ∀ x : Space, ℓ⁻¹ • x ∈ tsupport r.η →
      ∀ i p, |fderiv ℝ (atScale r.η ℓ) x (SI.speed i p)| ≤ M := by
  obtain ⟨M,b⟩ := r.compact.isCompact.exists_bound_of_continuousOn
    (r.smooth.continuous_fderiv (by simp)).continuousOn
  have := light_pos
  refine ⟨max M 1 * SI.light,by positivity,?_⟩
  intro ℓ l x h i p
  have q := one_pos.trans_le l
  rw [signal_deriv,← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
    ((b _ h).trans (le_max_left _ _)) ?_ (norm_nonneg _) (by positivity))
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr q).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ l)).trans (speed_cap _ _)

theorem gate_bound (e : χ s.2.1 ∈ Icc (0:ℝ) 1)
    (j : |fderiv ℝ χ s.2.1 (SI.speed i s.2.2)| ≤ M)
    (b : |u.1 s| ≤ L) (d : |u.2.1 s| ≤ C) :
    BoundedAt (gate y i χ u) (max L (C + L*M)) s := by
  have q : |χ s.2.1| ≤ 1 := (abs_of_nonneg e.1).trans_le e.2
  constructor
  · change |χ s.2.1 * u.1 s| ≤ _
    rw [abs_mul]
    exact ((mul_le_of_le_one_left (abs_nonneg _) q).trans b).trans (le_max_left _ _)
  rw [gate_drift]
  refine (abs_add_le _ _).trans (le_trans (add_le_add ?_ ?_) (le_max_right _ _))
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) q).trans d
  rw [flow,abs_mul]
  exact mul_le_mul b j (abs_nonneg _) ((abs_nonneg _).trans b)

theorem Patch.signal_bound (r : Patch k U) (c : Smooth k)
    (z : IsCompact (closure k.Ω)) (i : Fin 4) {V : ℝ} (p : 0 ≤ V) :
    ∃ L > (0:ℝ), ∀ {W : Set Space} (y : SI.System W) {ℓ : ℝ}, 1 ≤ ℓ → Aligned k y ℓ →
      ∀ α ≥ (0:ℝ), (∀ s, frequency y i s = α / ‖s.2.2‖^3) →
      ∀ s ∈ zoneCap k ℓ V, BoundedAt (signal r y i ℓ (max 1 α)) L s := by
  obtain ⟨C,b⟩ := Rapid.bounds r.m c z
  obtain ⟨M,_,h⟩ := patch_deriv r
  let A := 1 + Rapid.displacement C V
  let G := movePrice C V i + Rapid.displacement C V * (SI.light*C)
  have d : 0 < A := by
    have := light_pos
    have := b.positive
    unfold A Rapid.displacement
    positivity
  have w := d.trans_le (le_max_left A (G+A*M))
  refine ⟨_,w,?_⟩
  intro W y ℓ l f α q e s j
  by_cases x : ℓ⁻¹ • s.2.1 ∈ tsupport r.η
  · have a := r.support x
    have u := k.strip_subset (half_lt_self k.positive) a
    have d := protected_value b c f l a (j u) (e s) rfl q
    exact gate_bound (show atScale r.η ℓ s.2.1 ∈ Icc (0:ℝ) 1 from r.range _)
      (h ℓ l _ x i _) d.1 d.2
  obtain ⟨u,a⟩ := signal_local (y:=y) (i:=i) (ℓ:=ℓ) (t:=max 1 α) r s x
  rw [BoundedAt,u,a,abs_zero]
  exact ⟨w.le,w.le⟩

end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
