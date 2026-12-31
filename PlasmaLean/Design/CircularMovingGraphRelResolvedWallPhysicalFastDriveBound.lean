/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastLimits

/-! # A compact dipole bound independent of the magnetic field -/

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
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular


variable {χ : Weight}
namespace RadialTrial

/-- No bound on the magnetic field is required in this estimate. -/
theorem electric_bound (h : RadialTrial χ) (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (C : ℝ) :
    ∃ N > (0:ℝ), ∀ (E B : Flight.Field) t, (∀ x, ‖E.val t x‖ ≤ C) →
      Bound (drag χ m q E B t) N ∧
      ∀ z, drag χ m q E B t z ≠ 0 → ‖z.2.2‖ ≤ N ∧ z.2.2 ≠ 0 := by
  obtain ⟨R, p, a⟩ := h.tube
  let T := max 1 (‖q‖ * |C|)
  let F := (cylinder R R).indicator (fun _ => R * T)
  have j := cylinder_compact R R
  have d : MemLp F 2 ν := memLp_indicator_const _
    j.measurableSet.nullMeasurableSet _ (Or.inr j.measure_lt_top.ne)
  refine ⟨max R (size F), p.trans_le (le_max_left ..), ?_⟩
  intro E B t e
  have r : Continuous (drag χ m q E B t) := (h.time_cont t).sub
    ((stream_test m q E B h.smooth h.compact pm).eval_cont t)
  have g (x : Space) (i : Fin 6) (u : Space) (k : drag χ m q E B t (x, i, u) ≠ 0) :
      ‖x‖ ≤ R ∧ ‖u‖ ≤ R := by
    have b := (a i (t, x, u)).2
    rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at b
    exact (b fun f => k (by rw [h.magnetic_free, f]; simp)).2
  have L (z : Phase) : ‖drag χ m q E B t z‖ ≤ ‖F z‖ := by
    rcases z with ⟨x,i,u⟩
    by_cases k : drag χ m q E B t (x, i, u) = 0
    · rw [k, norm_zero]
      exact norm_nonneg _
    obtain ⟨w,v⟩ := g x i u k
    have b : (x, i, u) ∈ cylinder R R :=
      ⟨mem_closedBall_zero_iff.mpr w, mem_univ _, mem_closedBall_zero_iff.mpr v⟩
    have c : 0 ≤ T := zero_le_one.trans (le_max_left ..)
    rw [h.magnetic_free, norm_neg, show F _ = _ from indicator_of_mem b _,
      Real.norm_of_nonneg (mul_nonneg p.le c)]
    refine ((fderiv ℝ (χ i) (t, x, u)).le_opNorm _).trans
      (mul_le_mul (a i _).1 ?_ (norm_nonneg _) p.le)
    rw [Prod.norm_def, Prod.norm_def]
    refine max_le (by simpa using c) (max_le ((Average.V_bound (pm i) u).trans
      (le_max_left ..)) ?_)
    rw [norm_smul]
    exact (mul_le_mul (norm_le_pi_norm q i) ((e x).trans (le_abs_self _))
      (norm_nonneg _) (norm_nonneg _)).trans (le_max_right ..)
  have b := (self_bound d).mono (le_max_right R (size F))
  refine ⟨Bound.of_eLpNorm (d.mono r.aestronglyMeasurable (ae_of_all _ L))
    ((eLpNorm_mono r.aestronglyMeasurable L).trans b.eLp) b.nonneg, ?_⟩
  rintro ⟨x,i,u⟩ k
  refine ⟨(g x i u k).2.trans (le_max_left ..), ?_⟩
  intro j
  change u = 0 at j
  exact k (j.symm ▸ h.rest m q E B t x i)

theorem drive_bound (h : RadialTrial χ) (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (C : ℝ) :
    ∃ N > (0:ℝ), ∀ (E B : Flight.Field) t, (∀ x, ‖E.val t x‖ ≤ C) →
      (∀ x, ‖B.val t x‖ ≤ C) → Bound (drag χ m q E B t) N ∧
      ∀ z, drag χ m q E B t z ≠ 0 → ‖z.2.2‖ ≤ N ∧ z.2.2 ≠ 0 := by
  obtain ⟨N, n, h⟩ := h.electric_bound m q pm C
  exact ⟨N, n, fun E B t e _ => h E B t e⟩

end RadialTrial
end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
