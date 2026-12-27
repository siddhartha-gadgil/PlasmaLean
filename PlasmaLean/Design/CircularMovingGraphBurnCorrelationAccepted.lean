/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnCorrelationCoefficient

/-! # Gaussian correlation under independent rotations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace



/-- Conditional second moments of the actual incident pair, including
both launch normalizations and the two velocity acceptance factors. -/
theorem squares_accepted {d t T : ℝ} {k : ℝ → ℝ}
    (hd : 0 < d) (ht : 0 < t) (hT : T ∈ Icc 15 15.01)
    (share : t/(d+t) ∈ Icc 0.599 0.601) (pos : ∀ y, 0 ≤ k y)
    (cf : ContDiff ℝ 4 (fun x => k (energyAt T x)))
    (kf : HasCompactSupport (fun x => k (energyAt T x)))
    (ev : average T (fun E => k E * E) ≤ average T k * 48.5)
    (second : average T (fun E => k E ^ 2) ≤ 27) :
    let μ := (window_filter.cut hT).law
    let m := average T k
    squares μ μ (accepted window k d t T) ≤
      1.000031 * (2*m^2+0.16*(27-m^2)+0.362*(26*m)^2/337.5) := by
  let f := fun x => k (energyAt T x)
  let m := average T k
  have sf : Integrable (fun x => f x ^ 2) standard :=
    (cf.continuous.pow 2).integrable_of_hasCompactSupport (by
      simp only [sq]
      exact kf.mul_right)
  obtain ⟨w,coeff,v2⟩ := projection_coefficient hT pos cf.continuous kf ev
  obtain ⟨smooth,C,bound⟩ := radialRest_regular cf kf m w
  have rad : ∃ F : ℝ → ℝ, ∀ x, f x = F ‖x‖ := ⟨fun r => k (T*r^2),fun _ => rfl⟩
  have sec : (∫ x, f x ^ 2 ∂standard) ≤ 27 :=
    (energy_law T (fun E => k E ^ 2)).trans_le second
  have u : √(t/(d+t))^2 + √(d/(d+t))^2 = 1 := by
    rw [sq_sqrt (by positivity),sq_sqrt (by positivity)]
    field_simp
    ring
  obtain ⟨p,r⟩ := share_powers u (by rw [sq_sqrt (by positivity)]; exact share)
  refine squares_radial (window_filter.cut hT) sf (energy_law T k) coeff rad smooth bound sec v2
    (by positivity) (by positivity) u p r ?_
  intro x y
  unfold accepted
  rw [physical_relative hd ht (by linarith [hT.1])]
  have a := window_filter.range (energyAt T x)
  have b := window_filter.range (energyAt T y)
  refine ⟨mul_nonneg (mul_nonneg a.1 b.1) (pos _),mul_le_of_le_one_left (pos _) ?_⟩
  exact (mul_le_of_le_one_left b.1 a.2).trans b.2

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
