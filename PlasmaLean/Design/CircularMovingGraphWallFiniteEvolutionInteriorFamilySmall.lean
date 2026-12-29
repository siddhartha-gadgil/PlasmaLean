/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorFamilyKinetic

/-! # The zero-energy limit in the topology of launch profiles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Interior.MHD

open Hyperbolic

variable {μ p ρ γ T t R : ℝ} {a x : Space}
    {χ : Space → ℝ} {B V : Space → Space} {u : ℝ → Profile Index}
    {I : Set ℝ} {Ω : Set Space}

variable {C τ L : ℝ} {r : 0 < R}

variable {Z : Velocities a R L → ℝ → Profile Index}
    {P : Velocities a R L → ℝ → Space ≃ₜ Space}

/-- The launch topology only asks for pointwise convergence. The
common derivative bound rules out narrow peaks at vanishing cost. -/
theorem Branch.tendsto_origin (h : Branch Ω B μ p ρ γ a r L T C τ Z P)
    (gas : Gas μ p ρ γ) (j : ball a R ⊆ Ω) (l : 0 ≤ L) :
    Tendsto id (small Ω μ ρ a R L) (𝓝 (origin a R l)) := by
  have k : Tendsto (fun v : Velocities a R L => cost Ω μ ρ v.val)
      (small Ω μ ρ a R L) (𝓝 0) := tendsto_comap
  rw [tendsto_subtype_rng,tendsto_pi_nhds]
  intro x
  have b : Tendsto (fun v : Velocities a R L => (fun i => v.val x i))
      (small Ω μ ρ a R L) (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    apply Metric.tendsto_nhds.mpr
    intro ε e
    have q := h.bound
    have m : 0 < volume.real (ball x (ε/(6*C))) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume x (by positivity)).ne'
        measure_ball_lt_top.ne
    have p := mul_pos m (mul_pos (mul_pos gas.vacuum gas.mass) (pow_pos (half_pos e) 2))
    filter_upwards [k.eventually (gt_mem_nhds p)] with v hv
    rw [Real.dist_eq,Pi.zero_apply,sub_zero]
    exact lt_of_not_ge fun y => not_lt_of_ge (h.threshold gas j e v y) hv
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).tendsto _).comp b

theorem small_elim {W : Velocities a R L → Prop} (pm : 0 < μ) (pr : 0 < ρ)
    (h : ∀ᶠ v in small Ω μ ρ a R L, W v) :
    ∃ δ > (0:ℝ), ∀ v : Velocities a R L, cost Ω μ ρ v.val < δ → W v := by
  obtain ⟨δ,p,b⟩ := Metric.eventually_nhds_iff.mp (eventually_comap.mp h)
  refine ⟨δ,p,?_⟩
  intro v hv
  have n : 0 ≤ cost Ω μ ρ v.val :=
    integral_nonneg fun _ => mul_nonneg (mul_pos pm pr).le (sq_nonneg _)
  have d : dist (cost Ω μ ρ v.val) 0 < δ := by
    rwa [Real.dist_eq,sub_zero,abs_of_nonneg n]
  exact b d v rfl

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
