/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCausalDerivatives

/-! # Causal time smoothing of traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped Convolution
open scoped RealInnerProductSpace ContDiff

theorem Recovers.add {T : ℝ} {S : Set Y} {U V : ℕ → ℝ → Y → ℝ} {F G : ℝ → Y → ℝ}
    (h : Recovers T S U F) (g : Recovers T S V G) :
    Recovers T S (fun n t y => U n t y + V n t y) (fun t y => F t y + G t y) := by
  refine ⟨fun n => (h.approx n).add (g.approx n),h.target.add g.target,?_⟩
  have lim := h.limit.add g.limit
  rw [zero_add] at lim
  refine squeeze_zero (fun n => integral_nonneg fun z => norm_nonneg _) (fun n => ?_) lim
  have j := ((h.approx n).sub h.target).norm
  have k := ((g.approx n).sub g.target).norm
  refine le_trans (integral_mono ((((h.approx n).add (g.approx n)).sub
    (h.target.add g.target)).norm) (j.add k) ?_) (integral_add j k).le
  intro z
  change ‖(U n z.1 z.2 + V n z.1 z.2) - (F z.1 z.2 + G z.1 z.2)‖ ≤ _
  rw [add_sub_add_comm]
  exact norm_add_le _ _


open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species
open Translate
variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {α a b κ : ℝ}

variable {ks : ℕ → ℝ} {S : Set Y} {v : Y → Y}

theorem spin_recovery (i : Fin 6) (pa : 0 < a) (pb : 0 < b) (p : ∀ n, 0 < ks n)
    (lim : Tendsto ks atTop (𝓝 0)) (k : IsCompact S) (j : Fin 3) :
    Recovers T S (fun n t => rotation j (rotation j (profile r i a b (ks n) t)))
      (fun t => rotation j (rotation j (averaged r i a b t))) := by
  have h := tangent_smooth j
  have h₁ := first_recovery r i pa pb p lim k
    ((h.continuous_fderiv (by simp)).clm_apply h.continuous)
  have h₂ := second_recovery r i pa pb p lim k h.continuous
  convert h₁.add h₂ using 1
  · ext n t x
    exact rotation_twice (smooth_slice r i pa pb (p n) t) j x
  · ext t x
    exact rotation_twice (sweep_smooth (species_local r i t) (rectangle_smooth _ _)
      (rectangle_compact pa pb)) j x

theorem angular_recovery (i : Fin 6) (pa : 0 < a) (pb : 0 < b) (p : ∀ n, 0 < ks n)
    (lim : Tendsto ks atTop (𝓝 0)) (k : IsCompact S) :
    Recovers T S (fun n t => angular (profile r i a b (ks n) t))
      (fun t => angular (averaged r i a b t)) := by
  have h := spin_recovery r i pa pb p lim k
  unfold angular
  simp_rw [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
