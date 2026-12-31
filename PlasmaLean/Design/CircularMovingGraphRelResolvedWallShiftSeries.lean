/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallShiftInside

/-! # Summing disjoint starting bands against a Gaussian tail -/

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

def away (U : Set Space) (δ η : ℝ) (n : ℕ) :=
  outside U (2 * (((n : ℝ) * η) * δ))

theorem away_known (U : Set Space) (δ η : ℝ) (n : ℕ) (t : I) :
    MeasurableSet[available t] (away U δ η n) :=
  known_outside ..

theorem away_mono (U : Set Space) {δ η : ℝ} (p : 0 < η) (q : 0 < δ) (n : ℕ) :
    away U δ η (n + 1) ⊆ away U δ η n := by
  intro z s t
  apply s
  apply thickening_mono _ U t
  gcongr
  exact Nat.le_succ n

def SeriesBound (Q : Measure Book) (U : Set Space) (δ η C : ℝ) (n : ℕ) :=
  arrivals (Q.restrict (away U δ η n)) U ≤ 6 * C * η * (1 / 2 : ℝ) ^ n

theorem series_step [IsFiniteMeasure Q] (p : 0 < η) (q : 0 < δ) (i : 4 ≤ l)
    (b : Cohorts Q δ l η) (h : EntryBound Q U δ C)
    (n : ℕ) (j : (n : ℝ) * η ≤ 1)
    (w : (↑(n + 1) : ℝ) * η ≤ 1 → SeriesBound Q U δ η C (n + 1)) :
    SeriesBound Q U δ η C n := by
  let G := away U δ η n
  let T := away U δ η (n + 1)
  have g : ∀ t : I, MeasurableSet[available t] G := away_known U δ η n
  have k : ∀ t : I, MeasurableSet[available t] T := away_known U δ η (n + 1)
  have m : MeasurableSet G := measurable_outside ..
  have y : MeasurableSet T := measurable_outside ..
  have v := h.nonneg
  have a : 3 * C * η * (1 / 2 : ℝ) ^ n ≤ 6 * C * η * (1 / 2 : ℝ) ^ n := by gcongr; norm_num
  rcases le_total 1 ((↑(n + 1) : ℝ) * η) with t|t
  · refine (sector_cost i p b n j g Subset.rfl v ?_).trans a
    rw [← Nat.cast_add_one]
    exact (measureReal_mono (subset_univ G)).trans
      (h.total.trans (le_mul_of_one_le_right v t))
  have d : Q.real (G \ T) ≤ C * (((n : ℝ) + 1) * η) := by
    rw [← Nat.cast_add_one]
    exact (measureReal_mono (show G \ T ⊆ Tᶜ from fun _ z => z.2)).trans
      (h.near _ ⟨by positivity,t⟩)
  have e := sector_cost i p b n j (fun t => (g t).diff (k t)) sdiff_subset v d
  have r := mass_split (Q:=Q) G T {z | ∃ t ∈ I, particlePosition z t ∈ U} m y
  rw [inter_eq_self_of_subset_right (away_mono U p q n)] at r
  change arrivals (Q.restrict T) U + arrivals (Q.restrict (G \ T)) U =
    arrivals (Q.restrict G) U at r
  change arrivals (Q.restrict G) U ≤ _
  have f := w t
  change arrivals (Q.restrict T) U ≤ _ at f
  rw [pow_succ] at f
  linarith only [r,e,f]

/-- A linear entry density bound near an internal surface costs only
one power of the diffusive length. No logarithm is needed. -/
theorem inside [IsFiniteMeasure Q] (p : 0 < η) (q : 0 < δ) (i : 4 ≤ l)
    (b : Cohorts Q δ l η) (h : EntryBound Q U δ C) :
    arrivals Q U ≤ 6 * C * η := by
  have step (k : ℕ) : ∀ (n : ℕ), 1 < ((n : ℝ) + k) * η → (n : ℝ) * η ≤ 1 →
      SeriesBound Q U δ η C n := by
    induction k with
    | zero =>
      intro n v j
      rw [Nat.cast_zero,add_zero] at v
      exact False.elim (v.not_ge j)
    | succ k ih =>
      intro n v j
      refine series_step p q i b h n j (ih _ ?_)
      push_cast at v ⊢
      linarith only [v]
  obtain ⟨k,v⟩ := exists_nat_gt (1 / η)
  have a := step k 0 (by simpa using (div_lt_iff₀ p).mp v) (by simp)
  have m : away U δ η 0 = univ := by
    ext z
    simp [away,outside,mem_thickening_iff,not_lt_of_ge dist_nonneg]
  simpa only [SeriesBound,m,Measure.restrict_univ,pow_zero,mul_one] using a

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
