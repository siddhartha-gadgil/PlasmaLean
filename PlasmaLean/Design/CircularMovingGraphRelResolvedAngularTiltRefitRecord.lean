/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRefitClock

/-! # Continuous quartic records and attainment at the last feasible prefix -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved.Onset.Relaxation.Refit
open Set Filter Topology Metric

open Tritium

/-- Continuity is required for the energy ratio only at positive times. -/
structure Record (Y : ℝ → ℝ) (M : ℝ) : Prop where
  positive : 0 < M
  release : Tendsto (fun t => Y t/t^4) (𝓝[>] 0) (𝓝 M)
  regular : ContinuousOn (fun t => Y t/t^4) (Ioc (0:ℝ) 10)
  nonneg : ∀ t ∈ Ioc (0:ℝ) 10, 0 ≤ Y t

variable {Y : ℝ → ℝ} {M H η T : ℝ}

theorem Record.valid (f : Record Y M) (p : T ∈ Ioc (0:ℝ) 10) : Valid Y T := by
  have b : BddAbove (ratios Y T) := by
    obtain ⟨s,j,g⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (f.release (gt_mem_nhds (lt_add_one M)))
    have t : Icc s T ⊆ Ioc (0:ℝ) 10 :=
      fun _ h => ⟨lt_of_lt_of_le j h.1,h.2.trans p.2⟩
    obtain ⟨B,m⟩ := isCompact_Icc.bddAbove_image (f.regular.mono t)
    refine ⟨max (M+1) B,?_⟩
    rintro _ ⟨x,h,rfl⟩
    rcases lt_or_ge x s with e|e
    · exact le_max_of_le_left (le_of_lt (g ⟨h.1,e⟩))
    exact le_max_of_le_right (m ⟨x,⟨e,h.2⟩,rfl⟩)
  refine ⟨p.1,b,?_,f.positive.trans_le (le_of_tendsto f.release ?_)⟩
  · rintro _ ⟨s,h,rfl⟩
    exact div_nonneg (f.nonneg _ ⟨h.1,h.2.trans p.2⟩) (pow_nonneg h.1.le _)
  filter_upwards [Ioc_mem_nhdsGT p.1] with s h
  exact le_csSup b ⟨s,h,rfl⟩

theorem Record.from_left (f : Record Y M) (p : T ∈ Ioc (0:ℝ) 10) :
    Tendsto (fun t => Y t/t^4) (𝓝[<] T) (𝓝 (Y T/T^4)) := by
  refine (f.regular T p).tendsto.mono_left (nhdsWithin_le_of_mem ?_)
  filter_upwards [Ioo_mem_nhdsLT p.1] with s h
  exact ⟨h.1,h.2.le.trans p.2⟩

theorem Record.first_pos (f : Record Y M) (a : 0 < η) :
    horizon Y η ∈ Ioc (0:ℝ) 10 := by
  have h : |M-M| < η*M := by simpa only [sub_self,abs_zero] using mul_pos a f.positive
  obtain ⟨s,i,v⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((f.release.sub_const M).abs (gt_mem_nhds h))
  have w : 0 < s := i
  have p : 0 < min (s/2) 10 := by positivity
  refine ⟨p.trans_le (fits_le (H := M) ⟨p.le,min_le_right ..⟩ ?_),?_⟩
  · intro t j
    have k : t < s := (j.2.trans (min_le_left ..)).trans_lt (half_lt_self w)
    exact (accuracy j.1).mpr (le_of_lt (v ⟨j.1,k⟩))
  refine csSup_le ?_ (fun _ h => h.1.2)
  exact ⟨0,⟨le_rfl,by norm_num⟩,0,fun _ h => (h.1.not_ge h.2).elim⟩

theorem Record.attained (f : Record Y M) (a : 0 < η) (b : η < 1) :
    Fits Y (upper Y (horizon Y η)/(1+η)) η (horizon Y η) := by
  let T := horizon Y η
  have p : T ∈ Ioc (0:ℝ) 10 := f.first_pos a
  have w := f.valid p
  have i : 0 < 1+η := by positivity
  have g : 0 < 1-η := sub_pos.mpr b
  have l := f.from_left p
  have pair (s t : ℝ) (j : s ∈ Ioo (0:ℝ) T) (k : t ∈ Ioo (0:ℝ) T) :
      (1-η)*(Y s/s^4) ≤ (1+η)*(Y t/t^4) := by
    have z : Fits Y 0 η 0 := fun _ h => (h.1.not_ge h.2).elim
    have q : max s t < horizon Y η := max_lt j.2 k.2
    have hs : {t ∈ Icc (0:ℝ) 10 | ∃ H, Fits Y H η t}.Nonempty :=
      ⟨0,⟨le_rfl,by norm_num⟩,0,z⟩
    obtain ⟨x,⟨_,H,fit⟩,u⟩ := exists_lt_of_lt_csSup hs q
    have e := (abs_le.mp ((accuracy j.1).mp (fit s ⟨j.1,(le_max_left ..).trans u.le⟩))).2
    have d := (abs_le.mp ((accuracy k.1).mp (fit t ⟨k.1,(le_max_right ..).trans u.le⟩))).1
    linarith only [mul_le_mul_of_nonneg_left e g.le, mul_le_mul_of_nonneg_left d i.le]
  have h (t : ℝ) (k : t ∈ Ioo (0:ℝ) T) :
      (1-η)*upper Y T ≤ (1+η)*(Y t/t^4) := by
    apply (le_div_iff₀' g).mp
    apply csSup_le w.inhabited
    rintro _ ⟨s,j,rfl⟩
    apply (le_div_iff₀' g).mpr
    rcases j.2.eq_or_lt with r|r
    · rw [r]
      apply le_of_tendsto (l.const_mul _)
      filter_upwards [Ioo_mem_nhdsLT p.1] with x hx
      exact pair _ _ hx k
    exact pair _ _ ⟨j.1,r⟩ k
  refine w.fits_iff.mpr ⟨(mul_div_cancel₀ _ i.ne').ge,le_csInf w.inhabited ?_⟩
  rintro _ ⟨s,j,rfl⟩
  rw [← mul_div_assoc,div_le_iff₀' i]
  rcases j.2.eq_or_lt with r|r
  · rw [r]
    apply ge_of_tendsto (l.const_mul _)
    filter_upwards [Ioo_mem_nhdsLT p.1] with x hx
    exact h x hx
  exact h _ ⟨j.1,r⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved.Onset.Relaxation.Refit
