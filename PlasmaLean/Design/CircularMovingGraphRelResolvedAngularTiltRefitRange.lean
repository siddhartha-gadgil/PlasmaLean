/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationError
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumWidth

/-! # Optimal quartic coefficient on a prefix -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved.Onset.Relaxation.Refit
open Set Filter Topology Metric

open Tritium

/-- The value at release is excluded, so these are also the sharp bounds
for records which only attain their extremal ratios in a limit. -/
def ratios (Y : ℝ → ℝ) (T : ℝ) := (fun t => Y t / t^4) '' Ioc (0:ℝ) T

def upper (Y : ℝ → ℝ) (T : ℝ) := sSup (ratios Y T)
def lower (Y : ℝ → ℝ) (T : ℝ) := sInf (ratios Y T)
def midpoint (Y : ℝ → ℝ) (T : ℝ) := (upper Y T + lower Y T) / 2
def defect (Y : ℝ → ℝ) (T : ℝ) := (upper Y T - lower Y T) / (upper Y T + lower Y T)

structure Valid (Y : ℝ → ℝ) (T : ℝ) : Prop where
  pos : 0 < T
  bound : BddAbove (ratios Y T)
  nn : ∀ x ∈ ratios Y T, 0 ≤ x
  live : 0 < upper Y T

variable {Y : ℝ → ℝ} {T H η : ℝ}

theorem Valid.inhabited (v : Valid Y T) : (ratios Y T).Nonempty :=
  ⟨_, T, ⟨v.pos, le_rfl⟩, rfl⟩

theorem Valid.floor (v : Valid Y T) : 0 ≤ lower Y T := le_csInf v.inhabited v.nn

theorem Valid.order (v : Valid Y T) : lower Y T ≤ upper Y T := by
  obtain ⟨x,h⟩ := v.inhabited
  exact (csInf_le (show BddBelow (ratios Y T) from ⟨0,v.nn⟩) h).trans (le_csSup v.bound h)

theorem Valid.sum (v : Valid Y T) : 0 < upper Y T + lower Y T :=
  add_pos_of_pos_of_nonneg v.live v.floor

theorem Valid.mid (v : Valid Y T) : 0 < midpoint Y T := half_pos v.sum

theorem Valid.band (v : Valid Y T) : defect Y T ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr v.order) v.sum.le,
    (div_le_iff₀ v.sum).mpr (by linarith only [v.floor])⟩

theorem Valid.fits_iff (v : Valid Y T) :
    Fits Y H η T ↔ upper Y T ≤ (1+η)*H ∧ (1-η)*H ≤ lower Y T := by
  have i (t : ℝ) (p : 0 < t) :
      Accurate (Y t) H η t ↔ (1-η)*H ≤ Y t / t^4 ∧ Y t / t^4 ≤ (1+η)*H := by
    rw [accurate_iff zero_lt_one p, one_pow, one_mul, div_one, abs_le]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]
  constructor
  · intro f
    refine ⟨csSup_le v.inhabited ?_,le_csInf v.inhabited ?_⟩
    · rintro _ ⟨t,h,rfl⟩
      exact ((i t h.1).mp (f t h)).2
    · rintro _ ⟨t,h,rfl⟩
      exact ((i t h.1).mp (f t h)).1
  rintro ⟨u,l⟩ t h
  have m : Y t / t^4 ∈ ratios Y T := ⟨t,h,rfl⟩
  exact (i t h.1).mpr ⟨l.trans (csInf_le ⟨0,v.nn⟩ m), (le_csSup v.bound m).trans u⟩

theorem Valid.optimal (v : Valid Y T) : Fits Y (midpoint Y T) (defect Y T) T := by
  have e : defect Y T * midpoint Y T = (upper Y T - lower Y T) / 2 := by
    rw [defect,midpoint,← mul_div_assoc,div_mul_cancel₀ _ v.sum.ne']
  rw [v.fits_iff,add_mul,sub_mul,one_mul,e,midpoint]
  constructor <;> linarith

/-- Exact minimax relative error, for comparison against the fitted reference.
No monotonicity or continuity of the observed record is required. -/
theorem Valid.attainable (v : Valid Y T) (i : η ∈ Icc (0:ℝ) 1) :
    (∃ H, Fits Y H η T) ↔ defect Y T ≤ η := by
  constructor
  · rintro ⟨H,f⟩
    obtain ⟨a,b⟩ := v.fits_iff.mp f
    apply (div_le_iff₀ v.sum).mpr
    linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr i.2),
      mul_le_mul_of_nonneg_left b (add_nonneg zero_le_one i.1)]
  intro h
  obtain ⟨a,b⟩ := v.fits_iff.mp v.optimal
  refine ⟨midpoint Y T,v.fits_iff.mpr ⟨a.trans ?_,le_trans ?_ b⟩⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) v.mid.le
  · exact mul_le_mul_of_nonneg_right (by linarith) v.mid.le

theorem Valid.unique (v : Valid Y T) (q : 0 < lower Y T)
    (f : Fits Y H (defect Y T) T) : H = midpoint Y T := by
  have n : defect Y T < 1 := (div_lt_iff₀ v.sum).mpr (by linarith only [q])
  have e : defect Y T * midpoint Y T = (upper Y T - lower Y T) / 2 := by
    rw [defect,midpoint,← mul_div_assoc,div_mul_cancel₀ _ v.sum.ne']
  obtain ⟨a,b⟩ := v.fits_iff.mp f
  apply le_antisymm
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr n)
    rw [sub_mul _ _ (midpoint _ _), one_mul, e, midpoint]
    linarith only [b]
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg zero_lt_one v.band.1)
  rw [add_mul,one_mul,e,midpoint]
  linarith only [a]

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved.Onset.Relaxation.Refit
