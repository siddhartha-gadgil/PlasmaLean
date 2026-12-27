/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnIdentify
public import PlasmaLean.Design.CircularMovingGraphPlanarAllFields

/-! # Closing the uniform driven field bound up to the stopping time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Column
open Planar.Line
open Metric
open Planar.Kinetic
open Kernel.Local.Reaction Rel.Transfer

variable {F : Screen} {τ T A D L C e : ℝ}
    {d : Calibrated} {P : Parameters} {ν : Fin 6 → Space → ℝ}
    {W : ℝ → Space} {u₀ : ℝ → Cell} {g : Fin 6 → ℝ × ℝ → Space → ℝ}

theorem bound_to_stop (pt : 0 < τ)
    (h : ∀ t ∈ Ioo 0 τ, ∀ᵐ x : ℝ, ‖F (t,x)‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 τ) (x : ℝ) : ‖F (t,x)‖ ≤ C := by
  have y : t ∈ closure (Ioo 0 τ) := by rwa [closure_Ioo pt.ne]
  apply closure_minimal (t:= {s : ℝ | ‖F (s,x)‖ ≤ C}) _ (isClosed_le (by fun_prop) continuous_const) y
  intro s hs
  have a := Measure.dense_of_ae (h s hs)
  exact (isClosed_le (f:=fun z => ‖F (s,z)‖) (g:=fun _ => C)
    (by fun_prop) continuous_const).closure_subset (a x)

theorem kinetic_limit_bound (pt : 0 < τ) (lt : τ ≤ T)
    (w : ∀ t ∈ Ioo 0 τ, Planar.Kinetic.Tested t e L d P ν (electric W (current e L g))
      (magnetic W (current e L g)) u₀ g)
    (q : ∀ t ∈ Ioo 0 τ, Bounds t C L P u₀ g) (i : Incident W D)
    (u : ∀ᵐ x, integralTest Planar.Kinetic.weight (u₀ x) ≤ A) (p : 0 ≤ A)
    (n : ∀ᵐ x, integralTest (chargeTest e) (u₀ x) = 0)
    (id : ∀ t ∈ Ioo 0 τ, ∀ᵐ x, F (t,x) =
      (electric 0 (current e L g) (t,x),magnetic 0 (current e L g) (t,x))) :
    ∀ t ∈ Icc 0 τ, ∀ x, ‖F (t,x)‖ ≤ Planar.Kinetic.ceiling e (A+D^2/2) (3899*P.rate) T := by
  intro t ht x
  refine bound_to_stop pt ?_ ht x
  intro s hs
  have m : Planar.Kinetic.ceiling e (A+D^2/2) (3899*P.rate) s ≤
      Planar.Kinetic.ceiling e (A+D^2/2) (3899*P.rate) T := by
    have r := P.nonneg.2.2.2
    have v := hs.1.le
    have l := hs.2.le.trans lt
    unfold Planar.Kinetic.ceiling
    gcongr
  filter_upwards [id s hs,(w s hs).driven (q s hs) hs.1.le i u n] with y eq b
  rw [eq,Prod.norm_def]
  exact (max_le b.1 b.2).trans m


theorem stopped_bound {J : ℕ → ℝ × ℝ → Space} {S : ℕ → ℝ}
    (pt : ∀ n, 0 ≤ S n) (le : ∀ n, S n ≤ T) (lim : Tendsto S atTop (𝓝 τ))
    (conv : TendstoLocallyUniformly (fun n => stopField (J n) (S n)) F atTop)
    (bd : ∀ t ∈ Icc 0 τ, ∀ x, ‖F (t,x)‖ ≤ C) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 (S n), ∀ y : ℝ, |y| ≤ R →
      ‖electric 0 (J n) (t,y)‖ ≤ C+1 ∧ ‖magnetic 0 (J n) (t,y)‖ ≤ C+1 := by
  have cp : IsCompact (Icc (0:ℝ) T ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  have k := tendstoLocallyUniformly_iff_forall_isCompact.mp conv _ cp
  have v : 0 ≤ τ := ge_of_tendsto lim (Eventually.of_forall pt)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp k 1 zero_lt_one] with n hn t ht y hy
  have a := hn (t,y) ⟨⟨ht.1,ht.2.trans (le n)⟩,abs_le.mp hy⟩
  rw [stopField,stop_eq (z:=(t,y)) ht] at a
  have b : ‖F (t,y)‖ ≤ C := by
    rw [frozen_limit conv lim pt (t,y)]
    exact bd _ ⟨le_min v (le_max_left _ _),min_le_left _ _⟩ _
  rw [dist_comm,dist_eq_norm] at a
  have j := (norm_le_norm_add_norm_sub' _ _).trans (add_le_add b a.le)
  rw [Prod.norm_def] at j
  exact max_le_iff.mp j

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
