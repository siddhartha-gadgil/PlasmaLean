/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTouchForce

/-! # A two-sided test for an occupied band of normal momenta -/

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

def Band (ζ φ : Space → ℝ) (δ n : ℝ) (T : Set Kinetic.State) :=
  ∀ z ∈ T, ζ z.2.1 = 1 ∧ |φ z.2.1| ≤ δ / 8 ∧
    n ≤ ‖z.2.2‖ ∧ n / 2 ≤ |fderiv ℝ φ z.2.1 z.2.2|

theorem Derivatives.ready (k : Derivatives ζ φ B) (u : ∀ x, ζ x ∈ Icc (0 : ℝ) 1)
    (a : Rate y i α) (j : 1 ≤ α) (hp : 0 < P) (hm : 0 ≤ M)
    (h : Support D y i P) (m : ∀ᵐ z ∂occupied D y i 0 10, ‖lorentz y i z‖ ≤ M)
    (v : 0 < n) (l : Band ζ φ δ n T) :
    Budget D y i ζ φ (corrected y i φ α α⁻¹ P) δ α⁻¹
      (priceCap i P M B) (floor i P n) T := by
  have e := zero_lt_one.trans_le j
  have g := inv_pos.mpr e
  refine ⟨(le_max_left ..).trans (le_max_left ..),k.smooth,k.chart,u,
    fun z => (normal_bound i k.test z).trans ((le_max_right ..).trans (le_max_left ..)),
    corrected_mem y i k.chart _ g _,?_,?_,?_⟩
  · intro z
    exact (k.value y i e hp z).trans
      (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) g.le)
  · exact fun z f => ⟨(l z f).1,(l z f).2.1⟩
  filter_upwards [h,m] with z f w
  have s := k.work_cap y i e hp f
  refine ⟨(k.drift a e hp hm f w).trans (mul_le_mul_of_nonneg_right
    ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))) g.le),
    ⟨s.1,s.2.trans (mul_le_mul_of_nonneg_right
      ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))) g.le)⟩,?_⟩
  intro h₀
  change _ ≤ work i φ (corrected y i φ α α⁻¹ P) z
  rw [work_eq y i _ _ _ hp f, mul_comm (floor ..)]
  exact mul_le_mul_of_nonneg_left (floor_le i hp v g (inv_le_one_of_one_le₀ j)
    (l z h₀).2.2.1 f (l z h₀).2.2.2) g.le

end Touch
end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
