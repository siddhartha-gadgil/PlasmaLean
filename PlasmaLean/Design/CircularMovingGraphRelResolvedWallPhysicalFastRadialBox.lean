/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialControls

/-! # Spatial cost of exceptional collars -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular


variable {E : Set Space} {F : Phase → ℝ} {A h R : ℝ}

def box (E : Set Space) (R : ℝ) : Set Phase :=
  E ×ˢ (univ ×ˢ closedBall 0 R)

def mass (R : ℝ) : ℝ :=
  Species.μ.real (univ ×ˢ closedBall 0 R)

theorem box_bound (m : MeasurableSet E) (b : volume E ≠ ⊤)
    (u : AEStronglyMeasurable F ν) (p : 0 ≤ h)
    (r : ∀ z, F z ≠ 0 → z.1 ∈ E ∧ ‖z.2.2‖ ≤ R ∧ |F z| ≤ A)
    (j : volume.real E * mass R * A^2 ≤ h ^ 2) : Bound F h := by
  have z : MeasurableSet (box E R) := m.prod (MeasurableSet.univ.prod measurableSet_closedBall)
  have e : ν (box E R) = volume E * Species.μ (univ ×ˢ closedBall 0 R) := Measure.prod_prod _ _
  have fin : ν (box E R) ≠ ⊤ := by
    rw [e]
    exact ENNReal.mul_ne_top b
      ((isCompact_univ.prod (isCompact_closedBall ..)).measure_lt_top.ne)
  let G := (box E R).indicator fun _ => A
  have l : MemLp G 2 ν := memLp_indicator_const 2 z.nullMeasurableSet _ (.inr fin)
  have n (w : Phase) : ‖F w‖ ≤ ‖G w‖ := by
    by_cases x : F w = 0
    · simp [x]
    obtain ⟨a,b,c⟩ := r w x
    have i : w ∈ box E R := ⟨a,mem_univ _,mem_closedBall_zero_iff.mpr b⟩
    simpa only [Real.norm_eq_abs,G,indicator_of_mem i] using c.trans (le_abs_self _)

  have a := l.of_le u (Eventually.of_forall n)
  refine Bound.of_square a p ((integral_mono a.integrable_sq l.integrable_sq ?_).trans ?_)
  · intro y
    simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (n y) 2
  have eq : (fun w => G w ^ 2) = (box E R).indicator (fun _ => A^2) := by
    funext w
    by_cases a : w ∈ box E R <;> simp [G,a]
  rw [eq,integral_indicator_const _ z,smul_eq_mul,Measure.real,e,ENNReal.toReal_mul]
  exact j

theorem small_area (R A : ℝ) (p : 0 < h) :
    ∃ δ > (0:ℝ), ∀ E : Set Space, volume.real E ≤ δ →
      volume.real E * mass R * A^2 ≤ h^2 := by
  refine ⟨h^2/(mass R * A^2+1),by unfold mass; positivity,?_⟩
  intro E b
  rw [mul_assoc]
  apply le_trans _ ((le_div_iff₀ (by unfold mass; positivity)).mp b)
  exact mul_le_mul_of_nonneg_left (by linarith) measureReal_nonneg

theorem small_amplitude (M : ℝ) (p : 0 < h) :
    ∃ d > (0:ℝ), M*d^2 ≤ h^2 := by
  have c : Continuous (fun d : ℝ => M*d^2) := by fun_prop
  have q := c.continuousWithinAt (x:=0) (s:=Ioi 0)
  have v : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d,l,n⟩ := (v.and (q.eventually
    (gt_mem_nhds (show M*(0:ℝ)^2 < h^2 by simpa using sq_pos_of_pos p)))).exists
  exact ⟨d,l,le_of_lt n⟩

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
