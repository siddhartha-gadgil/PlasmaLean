/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCausalAngular

/-! # Causal time smoothing of traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped Convolution
open scoped RealInnerProductSpace ContDiff

namespace Recovers

variable {T : ℝ} {S : Set Y} {U : ℕ → ℝ → Y → ℝ} {F W : ℝ → Y → ℝ}

theorem mul (h : Recovers T S U F) (k : IsCompact S) (w : Confined T W) :
    Recovers T S (fun n t y => W t y * U n t y) (fun t y => W t y * F t y) := by
  obtain ⟨M,_,b⟩ := w.bound k
  have a : ∀ᵐ z ∂volume.restrict (Ioc 0 T ×ˢ S), ‖Function.uncurry W z‖ ≤ M := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod k.measurableSet)] with z hz
    exact b _ (Ioc_subset_Icc_self hz.1) _ hz.2
  have j (n : ℕ) := (h.approx n).bdd_mul w.meas.aestronglyMeasurable a
  have m := h.target.bdd_mul w.meas.aestronglyMeasurable a
  refine ⟨j,m,?_⟩
  have lim := h.limit.const_mul M
  rw [mul_zero] at lim
  refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) lim
  refine (integral_mono_ae ((j n).sub m).norm
    (((h.approx n).sub h.target).norm.const_mul M) ?_).trans (integral_const_mul _ _).le
  filter_upwards [a] with z hz
  change ‖W z.1 z.2 * U n z.1 z.2 - W z.1 z.2 * F z.1 z.2‖ ≤ _
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

theorem sum {ι : Type} {A : ι → ℕ → ℝ → Y → ℝ} {B : ι → ℝ → Y → ℝ}
    (s : Finset ι) (h : ∀ j, Recovers T S (A j) (B j)) :
    Recovers T S (fun n t y => ∑ j ∈ s, A j n t y) (fun t y => ∑ j ∈ s, B j t y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => integrable_zero _ _ _,integrable_zero _ _ _,by simp⟩
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem directional {A : ℕ → ℝ → Y → Y →L[ℝ] ℝ} {B : ℝ → Y → Y →L[ℝ] ℝ}
    (h : ∀ v : Y, Recovers T S (fun n t y => A n t y v) (fun t y => B t y v))
    (k : IsCompact S) {V : ℝ → Y → Y} (w : Confined T V) :
    Recovers T S (fun n t y => A n t y (V t y)) (fun t y => B t y (V t y)) := by
  let b := Module.finBasis ℝ Y
  have u (j : Fin (Module.finrank ℝ Y)) :=
    (h (b j)).mul k (w.through (b.coord j).continuous_of_finiteDimensional)
  have e (f : Y →L[ℝ] ℝ) (y : Y) : ∑ j, b.coord j y * f (b j) = f y := by
    simpa only [map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply] using
      congrArg f (b.sum_repr y)
  have r := sum Finset.univ u
  simp_rw [e] at r
  exact r

end Recovers

open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species
open Translate
variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {α a b κ : ℝ}

variable {ks : ℕ → ℝ} {S : Set Y} {v : Y → Y}

theorem transport_recovery (i : Fin 6) (pa : 0 < a) (pb : 0 < b) (p : ∀ n, 0 < ks n)
    (lim : Tendsto ks atTop (𝓝 0)) (k : IsCompact S) :
    Recovers T S (fun n t y => fderiv ℝ (profile r i a b (ks n) t) y (speciesFlow r i t y))
      (fun t y => fderiv ℝ (averaged r i a b t) y (speciesFlow r i t y)) :=
  Recovers.directional (A:=fun n t => fderiv ℝ (profile r i a b (ks n) t))
    (B:=fun t => fderiv ℝ (averaged r i a b t))
    (fun v => first_recovery r i pa pb p lim k (continuous_const (y:=v))) k (confined_flow r i)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
