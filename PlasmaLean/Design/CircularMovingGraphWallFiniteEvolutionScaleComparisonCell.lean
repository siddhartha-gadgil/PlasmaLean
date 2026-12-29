/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonSignals

/-! # Short-time estimates on each material cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum
namespace Scale
namespace Comparison

open Bath.Burn Bath.Burn.Rel Rel.Mild
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Flight Flight.Species
open Pulse Cuts PhaseData
open Spatial Stress MeteredRun
open scoped NNReal

variable {τ b c perm ξ η k L T Λ t : ℝ} {w : Device τ b} {D : Set Space}
    {P : ℝ → Space ≃ₜ Space} {C δ ρ σ ε : ℝ}

namespace Bulk

variable {B : Space → Space} {x : Space} {p s : ℝ}

structure Cell (D : Set Space) (P : ℝ → Space ≃ₜ Space)
    (B : Space → Space) (p s C : ℝ) : Prop where
  speed : ∀ x ∈ D, dist (P s x) x ≤ C*|s|
  field : ∀ x ∈ D, ‖pushField (P s) B (P s x)‖ ≤ C
  pressure : ∀ x ∈ D, |p * density (P s) (P s x) ^ ((4:ℝ)/3)| ≤ C
  field_error : ∀ x ∈ D, ‖pushField (P s) B (P s x) - B (P s x)‖ ≤ C*|s|
  pressure_error : ∀ x ∈ D, |p * density (P s) (P s x) ^ ((4:ℝ)/3) - p| ≤ C*|s|

theorem Cell.mono (h : Cell D P B p s C) {M : ℝ} (m : C ≤ M) :
    Cell D P B p s M := by
  have q := mul_le_mul_of_nonneg_right m (abs_nonneg s)
  exact ⟨fun x hx => (h.speed x hx).trans q,fun x hx => (h.field x hx).trans m,
    fun x hx => (h.pressure x hx).trans m,fun x hx => (h.field_error x hx).trans q,
    fun x hx => (h.pressure_error x hx).trans q⟩

theorem short_cell (h : Evolution.Regular P) (e : P 0 = Homeomorph.refl _)
    (c : IsCompact D) (b : ∀ x ∈ D, ContDiffAt ℝ 1 B x) (p : ℝ) :
    ∃ C > (0:ℝ), ∀ᶠ s : ℝ in 𝓝 0, Cell D P B p s C := by
  obtain ⟨M,pm,a⟩ := short (F:=signals P B p) c (fun x hx => signals_regular h e (b x hx))
  obtain ⟨N,pn,d⟩ := short (F:=fun z => P z.1 z.2) c
    (fun _ _ => (ContDiff.of_le h (by norm_num)).contDiffAt)
  have u := le_max_left (2*M) N
  have i : M ≤ max (2*M) N := le_trans (by linarith) u
  refine ⟨max (2*M) N,lt_of_lt_of_le pn (le_max_right _ _),?_⟩
  filter_upwards [a,d] with s g f
  have l := mul_le_mul_of_nonneg_right i (abs_nonneg s)
  have q (x : Space) (hx : x ∈ D) := g x hx
  simp only [launch e] at q
  simp only [Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub,
    signals,Real.norm_eq_abs] at q
  refine ⟨?_,fun x hx => (q x hx).1.1.trans i,fun x hx => (q x hx).1.2.1.trans i,
    ?_,fun x hx => (q x hx).2.2.1.trans l⟩
  · intro x hx
    have z := (f x hx).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right (2*M) N) (abs_nonneg s))
    simpa only [dist_eq_norm,e,Homeomorph.refl_apply,id_eq] using z
  intro x hx
  have y := (q x hx).2
  have b₀ := norm_sub_le_norm_sub_add_norm_sub (pushField (P s) B (P s x)) (B x) (B (P s x))
  rw [norm_sub_rev (B x)] at b₀
  apply b₀.trans
  exact (add_le_add y.1 y.2.2).trans ((by ring : M * |s| + M * |s| = 2*M * |s|).le.trans
    (mul_le_mul_of_nonneg_right u (abs_nonneg _)))

end Bulk
end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
