/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapTrace
public import PlasmaLean.Design.CircularGapSign
public import PlasmaLean.Design.CircularGapDrift
public import PlasmaLean.Design.CircularGapPotential

/-! # Rigidity of the straightened traces, without irrationality -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace TraceComparison
variable {X Y : Space → Space} {S T : AnglePoint → Space} {ω η b c : ℝ}
    (d : TraceComparison X Y S ω b c) (e : TraceComparison Y X T η (-b) (-c))

include d

theorem drift (len : ∀ p, ‖X (S p)‖^2 = ‖Y (S p)‖^2) :
    b*ω + c ≤ 0 := by
  obtain ⟨v,cv,pa,pu,eq⟩ := affine_part d.cf d.pa d.pu
  apply drift_sign cv pa pu (ω,1)
  intro p
  simpa [eq] using d.nonpositive len p

theorem same_of_no_drift (len : ∀ p, ‖X (S p)‖^2 = ‖Y (S p)‖^2)
    (hz : b*ω + c = 0) : ∀ p, Y (S p) = X (S p) := by
  obtain ⟨v,cv,pa,pu,eq⟩ := affine_part d.cf d.pa d.pu
  have nz (p) : fderiv ℝ d.F p (ω,1) = fderiv ℝ v p (ω,1) := by simp [eq,hz]
  have z := sign_rigidity cv pa pu (ω,1) (fun p => (nz p) ▸ d.nonpositive len p)
  intro p
  obtain ⟨a,ha,h⟩ := d.loss len p
  rw [nz,z] at h
  by_contra ne
  have pos := mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))
  linarith

include e

theorem order (same : range T = range S) (len : ∀ p, ‖X (S p)‖^2 = ‖Y (S p)‖^2) :
    0 ≤ b*(η-ω) ∧ (b*(η-ω) = 0 → (∀ p, Y (S p) = X (S p)) ∧ b = 0 ∧ c = 0) := by
  have rev (p) : ‖Y (T p)‖^2 = ‖X (T p)‖^2 := by
    obtain ⟨q,hq⟩ := (show T p ∈ range S by rw [← same]; exact mem_range_self p)
    rw [← hq]
    exact (len q).symm
  have a := d.drift len
  have f := e.drift rev
  refine ⟨by linarith,fun zero => ?_⟩
  have eq := d.same_of_no_drift len (by linarith)
  exact ⟨eq,d.zero_period eq⟩

end TraceComparison

end PlasmaLean.Circular.CoilControl
