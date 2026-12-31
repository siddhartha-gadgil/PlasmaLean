/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallShiftTail

/-! # Thermal path control and distance bands around internal surfaces -/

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

/-- All cohorts identifiable at the start, including selection by birth
time and momentum, share one tail estimate. -/
def Cohorts (Q : Measure Book) (δ l η : ℝ) : Prop :=
  ∀ r ∈ Icc η (1 : ℝ), ∀ G : Set Book, (∀ t : I, MeasurableSet[available t] G) →
    (Q.restrict G).real (excursion (2 * (r * δ))) ≤
      Q.real G * (3 * Real.exp (-(l * (r / η) ^ 2) / 2))

def outside (U : Set Space) (d : ℝ) :=
  {z : Book | origin z ∉ thickening d U}

theorem known_outside (U : Set Space) (d : ℝ) (t : I) :
    MeasurableSet[available t] (outside U d) :=
  Process.known_start isOpen_thickening.measurableSet.compl t

theorem measurable_outside (U : Set Space) (d : ℝ) : MeasurableSet (outside U d) :=
  available.le ⟨0,by norm_num [I]⟩ _ (known_outside ..)

theorem outside_visits [IsFiniteMeasure Q] (s : G ⊆ outside U d)
    (g : MeasurableSet G) :
    arrivals (Q.restrict G) U ≤ (Q.restrict G).real (excursion d) := by
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_restrict_mem g] with z j p
  obtain ⟨t,a,k⟩ := p
  refine ⟨t,a,le_of_not_gt fun h => s j (mem_thickening_iff.mpr ⟨_,k,?_⟩)⟩
  rw [origin,dist_comm]
  exact h

theorem bands_decay (n : ℕ) (h : 4 ≤ l) :
    ((n : ℝ) + 1) * Real.exp (-(l * (n : ℝ) ^ 2) / 2) ≤ (1 / 2 : ℝ) ^ n := by
  have p : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have e : Real.exp (-2) ≤ 1 / 4 := by
    have z : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have q : 4 ≤ Real.exp 2 := by
      rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith only [z]
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) q
  have j : Real.exp (-(l * (n : ℝ) ^ 2) / 2) ≤ (1 / 4 : ℝ) ^ n := by
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le e n)
    rw [← Real.exp_natCast_mul,Real.exp_le_exp]
    have k : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by norm_num) n
    linarith only [k,mul_le_mul_of_nonneg_right h (sq_nonneg (n:ℝ))]
  refine (mul_le_mul p j (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [← mul_pow]
  norm_num

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
