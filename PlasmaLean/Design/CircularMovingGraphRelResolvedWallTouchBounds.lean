/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTouchNormal

/-! # Uniform costs over a fixed compact surface patch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open WallBirth Bath.Burn.Retain
variable {d l : ℝ} {S : Set Space}


variable {Q E : Measure Book} {K β N : ℝ} {A U : Set Space}

variable {G : Set Book}

namespace Touch
variable {δ σ η C R : ℝ} {φ ζ : Space → ℝ} {z : Kinetic.State} {V : Set Space}

variable {u : Jet Kinetic.State} {T : Set Kinetic.State} {B n : ℝ}

structure Derivatives (ζ φ : Space → ℝ) (B : ℝ) : Prop where
  one : 1 ≤ B
  chart : ContDiff ℝ ∞ φ
  smooth : ContDiff ℝ ∞ ζ
  test : ∀ x, ‖fderiv ℝ ζ x‖ ≤ B
  grad : ∀ x, ‖fderiv ℝ φ x‖ ≤ B
  hess : ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ B

theorem derivatives (s : ContDiff ℝ ∞ φ) (v : HasCompactSupport φ)
    (t : ContDiff ℝ ∞ ζ) (w : HasCompactSupport ζ) :
    ∃ B, Derivatives ζ φ B := by
  obtain ⟨a,k⟩ := (w.fderiv ℝ).exists_bound_of_continuous (t.continuous_fderiv (by simp))
  obtain ⟨b,l⟩ := (v.fderiv ℝ).exists_bound_of_continuous (s.continuous_fderiv (by simp))
  obtain ⟨d,m⟩ := ((v.fderiv ℝ).fderiv ℝ).exists_bound_of_continuous
    ((contDiff_infty_iff_fderiv.mp s).2.continuous_fderiv (by simp))
  exact ⟨max (max 1 a) (max b d),(le_max_left ..).trans (le_max_left ..),s,t,
    fun x => (k x).trans ((le_max_right ..).trans (le_max_left ..)),
    fun x => (l x).trans ((le_max_left ..).trans (le_max_right ..)),
    fun x => (m x).trans ((le_max_right ..).trans (le_max_right ..))⟩

theorem normal_bound (i : Fin 4) (k : ∀ x, ‖fderiv ℝ φ x‖ ≤ B) (z : Kinetic.State) :
    |normal i φ z| ≤ B * SI.light :=
  ((fderiv ℝ φ z.2.1).le_opNorm _).trans
    (mul_le_mul (k _) (SI.speed_le i _) (norm_nonneg _) ((norm_nonneg _).trans (k z.2.1)))

def driftCap (i : Fin 4) (P M B : ℝ) :=
  SI.light / SI.rest i * B + SI.light / 2 * (P ^ 3 * SI.light * B + 5 * P ^ 2 * B * M)

def priceCap (i : Fin 4) (P M B : ℝ) :=
  max (max 1 (B * SI.light)) (max (offset P * B) (max (driftCap i P M B)
    (offset P * B * (B * SI.light))))

theorem Derivatives.value (k : Derivatives ζ φ B) (y : SI.System W) (i : Fin 4)
    (ha : 0 < α) (hp : 0 < P) (z : Kinetic.State) :
    |(corrected y i φ α α⁻¹ P).1 z - φ z.2.1| ≤ offset P * B * α⁻¹ := by
  have h := value_bound y i φ (inv_pos.mpr ha) ha hp z
  have u := gain_pos ha
  refine h.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (k.grad _) (by positivity)) u.le).trans_eq ?_)
  rw [gain,offset]
  ring

end Touch
end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
