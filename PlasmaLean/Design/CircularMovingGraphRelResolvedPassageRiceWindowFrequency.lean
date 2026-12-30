/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageScale

/-! # Oscillation at the angular diffusion length of an observation interval -/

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
namespace IntervalTest
variable {Δ : ℝ}

/-- Here `t` is the angular coefficient and `Δ` the half-width of the
observation interval. -/
structure Scale (t Δ : ℝ) : Prop where
  pos : 0 < Δ
  small : Δ ≤ 1
  rapid : 1 ≤ t*Δ

def order (t Δ : ℝ) := Real.sqrt (t * Δ)

def frequencyAt (ℓ t Δ : ℝ) := ℓ * t / order t Δ

theorem Scale.strength (q : Scale t Δ) : 1 ≤ t := by
  have p := pos_of_mul_pos_left (one_pos.trans_le q.rapid) q.pos.le
  exact q.rapid.trans (mul_le_of_le_one_right p.le q.small)

theorem Scale.bound (q : Scale t Δ) : 1 ≤ order t Δ := by
  simpa only [order,Real.sqrt_one] using Real.sqrt_le_sqrt q.rapid

theorem Scale.positive (q : Scale t Δ) : 0 < order t Δ := one_pos.trans_le q.bound

theorem Scale.square (q : Scale t Δ) : order t Δ ^ 2 = t * Δ :=
  Real.sq_sqrt (zero_le_one.trans q.rapid)

theorem Scale.ratio (q : Scale t Δ) : Δ / order t Δ = Real.sqrt Δ / Real.sqrt t := by
  have p := q.pos
  have e := one_pos.trans_le q.strength
  rw [order,Real.sqrt_mul e.le]
  field_simp
  rw [Real.sq_sqrt p.le]

theorem Scale.linear (q : Scale t Δ) (l : 0 < ℓ)
    (v : |a| ≤ M/(t*ℓ)) (z : ℝ) :
    |frequencyAt ℓ t Δ * Real.cos z * a| ≤ M := by
  have c := one_pos.trans_le q.strength
  have p := q.positive
  have h : 0 ≤ frequencyAt ℓ t Δ := by unfold frequencyAt; positivity
  have e : frequencyAt ℓ t Δ ≤ t*ℓ :=
    (div_le_self (by positivity : 0 ≤ ℓ*t) q.bound).trans_eq (mul_comm _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg h]
  exact (mul_le_mul ((mul_le_of_le_one_right h (Real.abs_cos_le_one _)).trans e)
    v (abs_nonneg _) (by positivity)).trans_eq (mul_div_cancel₀ M (by positivity))

theorem Scale.quadratic (q : Scale t Δ) (l : 0 < ℓ) (b : 0 ≤ M)
    (v : |a| ≤ M/(t*ℓ)) (j : |L| ≤ C/ℓ) (z : ℝ) :
    |frequencyAt ℓ t Δ ^ 2 * Real.sin z * a * L| ≤ M*C/Δ := by
  have e := one_pos.trans_le q.strength
  have p := q.pos
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have r := mul_le_of_le_one_right (sq_nonneg (frequencyAt ℓ t Δ)) (Real.abs_sin_le_one z)
  refine (mul_le_mul (mul_le_mul r v (abs_nonneg _) (sq_nonneg _)) j
    (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [frequencyAt,div_pow,q.square]
  field_simp

theorem Scale.expand (q : Scale t Δ) (b : 0 ≤ C) : C ≤ C / Δ :=
  (le_div_iff₀ q.pos).mpr (mul_le_of_le_one_right b q.small)

end IntervalTest
end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
