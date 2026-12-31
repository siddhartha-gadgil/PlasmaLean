/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRefitRange

/-! # Quartic refitting clocks with arbitrary coefficients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved.Onset.Relaxation.Refit
open Set Filter Topology Metric

open Tritium

/-- Longest initial interval admitting one fitted coefficient throughout. -/
def horizon (Y : ℝ → ℝ) (η : ℝ) :=
  sSup {t ∈ Icc (0:ℝ) 10 | ∃ H, Fits Y H η t}

/-- Fitting only the two endpoints allows intervening losses of accuracy.
The release datum is the limiting coefficient M. -/
def last (Y : ℝ → ℝ) (M η : ℝ) :=
  sSup {t ∈ Icc (0:ℝ) 10 |
    0 < t → ∃ H, |M-H| ≤ η*H ∧ Accurate (Y t) H η t}

/-- Relative tolerance in the release-anchored profile corresponding to
a free coefficient at tolerance η. -/
def expanded (η : ℝ) := 2*η/(1+η)

variable {Y : ℝ → ℝ} {H M T R z η k t : ℝ}

theorem expand_mem (a : 0 < η) (b : η < 1) :
    η < expanded η ∧ expanded η < 1 := by
  have p : 0 < 1+η := by positivity
  rw [expanded,lt_div_iff₀ p,div_lt_iff₀ p]
  exact ⟨by linarith only [mul_lt_mul_of_pos_left b a],by linarith only [b]⟩

theorem expand_id (a : 0 < η) : (1-expanded η)*(1+η) = 1-η := by
  rw [sub_mul,expanded,div_mul_cancel₀ _ (by positivity : 1+η ≠ 0)]
  ring

theorem accuracy (p : 0 < t) :
    Accurate (Y t) H η t ↔ |Y t / t^4 - H| ≤ η*H := by
  rw [accurate_iff zero_lt_one p,one_pow,one_mul,div_one]

theorem launch (f : Tendsto (fun t => Y t / t^4) (𝓝[>] 0) (𝓝 M)) (h : 0 < T)
    (w : Fits Y H η T) : |M-H| ≤ η*H := by
  apply le_of_tendsto (f.sub_const H).abs
  filter_upwards [Ioc_mem_nhdsGT h] with t ht
  exact (accuracy ht.1).mp (w t ht)

theorem first_le_last (f : Tendsto (fun t => Y t / t^4) (𝓝[>] 0) (𝓝 M)) :
    horizon Y η ≤ last Y M η := by
  have i : Fits Y 0 η 0 := fun _ h => (h.1.not_ge h.2).elim
  refine csSup_le_csSup ⟨10,fun _ h => h.1.2⟩
    ⟨0,⟨le_rfl,by norm_num⟩,0,i⟩ ?_
  rintro t ⟨p,H,k⟩
  exact ⟨p,fun q => ⟨H,launch f q k,k t ⟨q,le_rfl⟩⟩⟩

theorem fits_le (p : T ∈ Icc (0:ℝ) 10) (f : Fits Y H η T) :
    T ≤ horizon Y η :=
  le_csSup ⟨10,fun _ h => h.1.2⟩ ⟨p,H,f⟩

theorem last_le (h : 0 ≤ T)
    (n : ∀ t ∈ Ioc (0:ℝ) 10, ∀ H : ℝ, |M-H| ≤ η*H → Accurate (Y t) H η t → t ≤ T) :
    last Y M η ≤ T := by
  apply csSup_le
  · exact ⟨0,⟨le_rfl,by norm_num⟩,fun p => (lt_irrefl _ p).elim⟩
  rintro t ⟨p,w⟩
  rcases p.1.eq_or_lt with q|q
  · exact q ▸ h
  obtain ⟨H,i,j⟩ := w q
  exact n t ⟨q,p.2⟩ H i j

structure Timing (Y : ℝ → ℝ) (M η R z k : ℝ) : Prop where
  early : ∃ H > (0:ℝ), ∀ t ∈ Ioc (0:ℝ) 10, R*t ≤ z-k → Accurate (Y t) H η t
  necessary : ∀ t ∈ Ioc (0:ℝ) 10, ∀ H : ℝ, |M-H| ≤ η*H → Accurate (Y t) H η t →
    R*t ≤ z+k
  horizons : z-k ≤ R*horizon Y η ∧ R*horizon Y η ≤ R*last Y M η ∧ R*last Y M η ≤ z+k

theorem timing_of_bounds (f : Tendsto (fun t => Y t / t^4) (𝓝[>] 0) (𝓝 M))
    (p : 0 < R) (u : 0 < z) (o : 0 < k) (l : z ≤ R)
    (early : ∃ H > (0:ℝ), ∀ t ∈ Ioc (0:ℝ) 10, R*t ≤ z-k → Accurate (Y t) H η t)
    (late : ∀ t ∈ Ioc (0:ℝ) 10, ∀ H : ℝ, |M-H| ≤ η*H → Accurate (Y t) H η t →
      R*t ≤ z+k) : Timing Y M η R z k := by
  refine ⟨early,late,?_,mul_le_mul_of_nonneg_left (first_le_last f) p.le,?_⟩
  · apply (div_le_iff₀' p).mp
    rcases le_total (z-k) 0 with a|a
    · apply (div_nonpos_of_nonpos_of_nonneg a p.le).trans
      exact fits_le (H := 0) ⟨le_rfl,by norm_num⟩ fun _ h => (h.1.not_ge h.2).elim
    have i : (z-k)/R ≤ 10 := (div_le_iff₀ p).mpr (by linarith)
    obtain ⟨H,_,h⟩ := early
    exact fits_le (H := H) ⟨div_nonneg a p.le,i⟩
      fun t j => h _ ⟨j.1,j.2.trans i⟩ ((le_div_iff₀' p).mp j.2)
  apply (le_div_iff₀' p).mp
  exact last_le (by positivity) fun t i H a b => (le_div_iff₀' p).mpr (late _ i H a b)

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved.Onset.Relaxation.Refit
