/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallShiftBands

/-! # From cohort displacements to visits inside a plasma -/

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

variable {δ η C : ℝ}

/-- Linear growth of the mass entering successive neighbourhoods of U,
up to the fixed length scale. The total includes later births. -/
structure EntryBound (Q : Measure Book) (U : Set Space) (δ C : ℝ) : Prop where
  total : Q.real univ ≤ C
  near : ∀ r ∈ Ioc (0 : ℝ) 1, Q.real (outside U (2 * (r * δ)))ᶜ ≤ C * r

theorem EntryBound.nonneg (m : EntryBound Q U δ C) : 0 ≤ C :=
  measureReal_nonneg.trans m.total

theorem sector_cost [IsFiniteMeasure Q] (i : 4 ≤ l) (p : 0 < η)
    (b : Cohorts Q δ l η) (n : ℕ) (j : (n : ℝ) * η ≤ 1)
    (g : ∀ t : I, MeasurableSet[available t] G)
    (s : G ⊆ outside U (2 * (((n : ℝ) * η) * δ)))
    (c : 0 ≤ C) (h : Q.real G ≤ C * (((n : ℝ) + 1) * η)) :
    arrivals (Q.restrict G) U ≤ 3 * C * η * (1 / 2 : ℝ) ^ n := by
  by_cases z : n = 0
  · have a : arrivals (Q.restrict G) U ≤ (Q.restrict G).real univ :=
      measureReal_mono (subset_univ _)
    have u : (Q.restrict G).real univ = Q.real G := by
      rw [measureReal_def,measureReal_def,Measure.restrict_apply_univ]
    rw [u] at a
    subst n
    simp only [Nat.cast_zero,zero_add,one_mul] at h
    rw [pow_zero,mul_one]
    exact (a.trans h).trans (by nlinarith only [mul_nonneg c p.le])
  have a : η ≤ (n : ℝ) * η :=
    le_mul_of_one_le_left p.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z)
  have m := available.le ⟨0,by norm_num [I]⟩ _ (g ⟨0,by norm_num [I]⟩)
  have v := (outside_visits s m (Q:=Q)).trans (b _ ⟨a,j⟩ G g)
  rw [mul_div_cancel_right₀ _ p.ne'] at v
  refine v.trans ((mul_le_mul_of_nonneg_right h (by positivity)).trans ?_)
  have f := mul_le_mul_of_nonneg_left (bands_decay n i) (by positivity : 0 ≤ 3 * C * η)
  linarith only [f]

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
