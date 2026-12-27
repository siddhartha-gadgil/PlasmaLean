/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionFastBand

/-! # Smooth common saturation for the three fast transfer moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer

open Fields Real MeasureTheory Set Filter Topology Metric Mild Flight.Species
open Kernel.Local.Reaction (Parameters species_ae events lossU birthU birthK)
open scoped ENNReal NNReal

namespace Window

open scoped ContDiff

/-- One smooth clock for all three transfer samples. The continuation
above count four keeps the effective count bounded by five. -/
def fastClock (n : ℝ) := 12 / (4 + (n-4) * smoothTransition (n-4))

/-- The denominator is positive on the whole real line. -/
theorem fastDen (n : ℝ) : 4 ≤ 4 + (n-4) * smoothTransition (n-4) := by
  by_cases h : n ≤ 4
  · rw [smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),mul_zero,add_zero]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (le_of_not_ge h))
    (smoothTransition.nonneg _))

/-- Regularity of the continuation at both ends of the transition interval. -/
theorem fastClock_smooth : ContDiff ℝ ∞ fastClock := by
  have c : ContDiff ℝ ∞ (fun n : ℝ => n-4) := contDiff_id.sub contDiff_const
  exact contDiff_const.div (contDiff_const.add (c.mul (smoothTransition.contDiff.comp c)))
    (fun n => (lt_of_lt_of_le (by norm_num : (0:ℝ) < 4) (fastDen n)).ne')

/-- No change on or below the physical count plateau. -/
theorem fastClock_eq {n : ℝ} (h : n ≤ 4) : fastClock n = 3 := by
  rw [fastClock,smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]
  norm_num

/-- At high count the product of clock and count is constant. -/
theorem fastClock_sat {n : ℝ} (h : 5 ≤ n) : fastClock n * n = 12 := by
  rw [fastClock,smoothTransition.one_of_one_le (by linarith : 1 ≤ n-4),
    mul_one,add_sub_cancel,div_mul_cancel₀ _ (by linarith)]

/-- Bounds uniform in the fast count, with no clipping assumption. -/
theorem fastClock_range {n : ℝ} (h : 0 ≤ n) :
    fastClock n ∈ Icc 0 3 ∧ fastClock n * n ∈ Icc 0 15 := by
  have p : 0 < 4 + (n-4) * smoothTransition (n-4) :=
    lt_of_lt_of_le (by norm_num) (fastDen n)
  have a : 0 ≤ fastClock n := div_nonneg (by norm_num) p.le
  have b : fastClock n ≤ 3 := (div_le_iff₀ p).mpr (by linarith only [fastDen n])
  refine ⟨⟨a,b⟩,mul_nonneg a h,?_⟩
  by_cases d : 5 ≤ n
  · rw [fastClock_sat d]
    norm_num
  exact (mul_le_mul b (le_of_not_ge d) h (by norm_num)).trans (by norm_num)

variable (w : Window)

/-- Unactivated count transferred from fast to slow helium per second. -/
def J (u : Cell) := fastClock (w.number 4 u) * w.number 4 u

/-- Unactivated kinetic power leaving the fast population. -/
def Ptr (u : Cell) := fastClock (w.number 4 u) * w.fastK u

/-- Unactivated pressure observable leaving the same fast population. -/
def PU (u : Cell) := fastClock (w.number 4 u) * w.fastU u

/-- Regularity of the common transfer coefficient. -/
theorem fastClock_reg : Reg (fun _ u => fastClock (w.number 4 u)) :=
  (w.count_reg 4).smooth (fastClock_smooth.of_le (by simp))

/-- Regularity of the transferred count. -/
theorem J_reg : Reg (fun _ => w.J) := w.fastClock_reg.mul (w.count_reg 4)

/-- Regularity of the kinetic transfer power. -/
theorem Ptr_reg (h : w.AlphaBand) : Reg (fun _ => w.Ptr) :=
  w.fastClock_reg.mul h.fastK_reg

/-- Regularity of the pressure transfer rate. -/
theorem PU_reg (h : w.AlphaBand) : Reg (fun _ => w.PU) :=
  w.fastClock_reg.mul h.fastU_reg

/-- Total count remains uniformly bounded across all clipped fibers. -/
theorem J_bound (u : Cell) : w.J u ∈ Icc 0 15 :=
  (fastClock_range (w.count_positive 4 u)).2

/-- Exact relative bounds and absolute ceiling on both transfer rates. -/
theorem transfer_bounds (h : w.AlphaBand) (u : Cell) :
    w.Ptr u ∈ Icc (1000*w.J u) (7000*w.J u) ∧
    w.PU u ∈ Icc (0.999*w.Ptr u) (w.Ptr u) ∧
    w.Ptr u ∈ Icc 0 105000 := by
  have e := (fastClock_range (w.count_positive 4 u)).1.1
  obtain ⟨a,b⟩ := h.moments u
  have d : w.Ptr u ∈ Icc (1000*w.J u) (7000*w.J u) := by
    rw [Ptr,J,mul_left_comm (1000:ℝ),mul_left_comm (7000:ℝ)]
    exact ⟨mul_le_mul_of_nonneg_left a.1 e,mul_le_mul_of_nonneg_left a.2 e⟩
  refine ⟨d,?_,?_⟩
  · rw [PU,Ptr,mul_left_comm (0.999:ℝ)]
    exact ⟨mul_le_mul_of_nonneg_left b.1 e,mul_le_mul_of_nonneg_left b.2 e⟩
  · have q := w.J_bound u
    exact ⟨by linarith only [d.1,q.1],by linarith only [d.2,q.2]⟩

/-- No saturation acts when the fast count is in the controller plateau. -/
theorem transfer_eq {u : Cell} (n : w.number 4 u ≤ 4) :
    w.J u = 3*w.number 4 u ∧ w.Ptr u = 3*w.fastK u ∧ w.PU u = 3*w.fastU u := by
  simp only [J,Ptr,PU,fastClock_eq n,and_self]

end Window

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
