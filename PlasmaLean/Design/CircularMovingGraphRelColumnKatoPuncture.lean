/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoRaw
public import PlasmaLean.Design.CircularMovingGraphRelColumnRadialSlope

/-! # Removing the fixed-width errors in the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {T h : ℝ} {χ : ℝ → Y → ℝ} {K : Set Y}

def puncture (h : ℝ) (χ : ℝ → Y → ℝ) (t : ℝ) (x : Y) :=
  χ t x * (1-Radial.rad h x)

theorem punctured (c : Probe T K χ) (p : 0 < h) :
    Probe T (K ∩ {x | h ≤ ‖x.2‖}) (puncture h χ) := by
  refine ⟨c.smooth.mul (contDiff_const.sub (((Radial.rad_smooth p).of_le
    (by simp)).comp contDiff_snd)),c.compact.inter_right
    (isClosed_le continuous_const continuous_snd.norm),?_,?_,?_⟩
  · intro t x hx
    by_cases l : x ∈ K
    · have u : ‖x.2‖ < h := lt_of_not_ge (fun g => hx ⟨l,g⟩)
      simp [puncture,(Radial.near p u).eq_of_nhds]
    simp [puncture,c.off _ x l]
  · intro t ht x
    exact mul_nonneg (c.sign t ht x) (sub_nonneg.mpr (Radial.range_scaled _ _).2)
  intro t z x y e
  simp [puncture,Radial.rad,e,c.spin t z x y e]

theorem punctured_deriv (c : Probe T K χ) (p : 0 < h) (t : ℝ) (x V : Y) :
    dt (puncture h χ) t x + fderiv ℝ (puncture h χ t) x V =
    (dt χ t x + fderiv ℝ (χ t) x V) * (1-Radial.rad h x) -
    χ t x * fderiv ℝ (Radial.rad h) x V := by
  have m := (slice_space c.smooth t).differentiable one_ne_zero x
  have n := (Radial.rad_smooth p).differentiable (by simp) x
  have j : dt (puncture h χ) t x = dt χ t x * (1-Radial.rad h x) :=
    (((slice_time c.smooth x).differentiable one_ne_zero t).hasDerivAt.mul_const _).deriv
  rw [j]
  unfold puncture
  erw [fderiv_mul m (n.const_sub 1),fderiv_const_sub]
  simp
  ring

theorem punctured_bound {h : ℝ} (t : ℝ) (x : Y) :
    |puncture h χ t x| ≤ |χ t x| := by
  have a : Radial.rad h x ∈ Icc (0:ℝ) 1 := Radial.range_scaled _ _
  rw [puncture,abs_mul,abs_of_nonneg (sub_nonneg.mpr a.2)]
  exact mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ a.1)

theorem angular_dom {C : ℝ} (m : 0 ≤ C)
    (a : ∀ h : ℝ, 0 < h → ∀ t, |deriv (Radial.scaled h) t| ≤ C/h)
    (p : 0 < h) (x V : Y) :
    |fderiv ℝ (Radial.rad h) x V| ≤ (1/‖x.2‖) * (2*C*‖V‖) := by
  by_cases l : 2*h < ‖x.2‖
  · rw [(Radial.far p l).fderiv_eq]
    simp
    positivity
  by_cases z : x.2 = 0
  · rw [(Radial.near p (y:=x) (by simpa [z] using p)).fderiv_eq]
    simp [z]
  have v := norm_pos_iff.mpr z
  apply (Radial.radial_slope p m (a h p) x V).trans
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (not_lt.mp l)
    (show 0 ≤ C * ‖V‖ by positivity)]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
