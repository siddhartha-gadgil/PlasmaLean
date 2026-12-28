/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorForce

/-! # A uniform-integrability estimate for the normal source difference -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}


variable {H' : ℝ → Space}
    (r : Realization T e M P D Z L d par angle H l r₀)
    (s : Realization T e M P D Z L d par angle H' l r₀)

private theorem normal_arithmetic {x y p q a b m X Y Z V W U K B t h : ℝ}
    (x₁ : |x| ≤ V*X + W*t) (y₁ : |y| ≤ V*Y + W*t)
    (p₁ : |p-q| ≤ U*Z+B) (a₁ : |a-b| ≤ K*Z)
    (u : 0 ≤ U) (k : 0 ≤ K) (z : Z ≤ X+Y) (h₁ : t ≤ h) (h₂ : 0 ≤ t) :
    |m*x+p+a-(m*y+q+b)| ≤ (|m| *V+K+U)*(X+Y) + (2*|m| *|W| *h+B) := by
  have w : W*t ≤ |W| *h := mul_le_mul (le_abs_self _) h₁ h₂ (abs_nonneg _)
  rw [show m*x+p+a-(m*y+q+b) = m*(x-y)+(p-q)+(a-b) by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) a₁).trans
  rw [abs_mul]
  have r := mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add x₁ y₁)) (abs_nonneg m)
  linarith [mul_le_mul_of_nonneg_left w (abs_nonneg m),mul_le_mul_of_nonneg_left z u,
    mul_le_mul_of_nonneg_left z k]

def pairedError (z : ℝ × ℝ) :=
  overall (linePhase r.b r.g) (ballistic l r₀) L z +
    overall (linePhase s.b s.g) (ballistic l r₀) L z

include r in
theorem normal_tail_data (i : Fin 6) :
    Measurable (scatter angle i (normalSpeed L i)) := by
  exact ((r.measurable i).comp continuous_norm.measurable).mul
    (Bath.AngleTest.lap_cont ((normalSpeed_smooth L i).of_le (by simp))).measurable

/-- The singular angular generator contributes a tail with arbitrary
cutoff U. The other nonlinear errors are controlled by the two distances
to the common free-streamed launch plus one explicit time factor. -/
theorem normal_remainder (a : Launch l L) (b : Launch r₀ L) (ten : T ≤ 10) (i : Fin 6) :
    ∃ K A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ U ≥ (0:ℝ), ∀ h ≤ T,
      ∀ᵐ z ∂volume.restrict (front h),
        |normalTerm r i z - normalTerm s i z| ≤
          (K+U)*pairedError r s z +
          (A*h + C*tail (scatter angle i (normalSpeed L i)) L U) := by
  let C := max r.C s.C
  have p := enlarge_phase r.solution.bounds.phase (le_max_left r.C s.C)
  have q := enlarge_phase s.solution.bounds.phase (le_max_right r.C s.C)
  have pc : 0 ≤ C := ((p i).2 0 0).1.trans ((p i).2 0 0).2
  obtain ⟨B,v⟩ := ballistic_box l r₀
  obtain ⟨K,pk,f⟩ := reaction_difference par d C L pc i
  let F := D + drivenEnvelope e M P D T par
  let W := B*(4*currentCeiling e C L/masses i)*volume.real (closedBall (0:Space) L)
  refine ⟨|charges e i| * ((|F|+|F|)/masses i)+K,2*|charges e i| * |W|,C+C,
    by positivity,by positivity,?_⟩
  intro U pu h ht
  filter_upwards [ae_restrict_mem (front_meas h),ae_mono (front_le ht) r.solution.bounds.packed,
    ae_mono (front_le ht) s.solution.bounds.packed,
    ae_mono (front_le ht) (r.solution.fields r.incident),
    ae_mono (front_le ht) (s.solution.fields s.incident)] with z hz c₁ c₂ t₁ t₂
  have x := actual_normal a b v p i H hz.1.1.le t₁.1 t₁.2
  have y := actual_normal a b v q i H' hz.1.1.le t₂.1 t₂.2
  have j := moment_difference p q i z (normal_tail_data r i)
    (scatter_int (normalSpeed_smooth L i) i r.sing) pu
  have k := f p q (enlarge_pack c₁ (le_max_left _ _)) (enlarge_pack c₂ (le_max_right _ _))
  have d := distance_total (linePhase r.b r.g) (linePhase s.b s.g) L i z
  have m := j.trans (add_le_add_left (mul_le_mul_of_nonneg_left d pu) _)
  rw [normal_term_inside r i (ht.trans ten) hz,normal_term_inside s i (ht.trans ten) hz,
    normalGenerator_eq r.solution.bounds.phase r.sing,normalGenerator_eq s.solution.bounds.phase s.sing]
  exact normal_arithmetic x y m k pu pk (overall_tri p q v L z) hz.1.2 hz.1.1.le

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
