/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSolidSeam

/-! # Polar coordinates away from the axis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace Solid

variable {R z S w : ℝ → ℝ → ℝ} {a t u : ℝ} {x y : ℂ}

/-- Orthogonal projection to the equatorial plane. -/
def hor (p : Space) : ℂ := ↑(p 0) + ↑(p 1) * Complex.I

/-- Cylindrical coordinates computed with the circle, independent of angle lifts. -/
def pack (u : Circle) (x : ℂ) : Space :=
  WithLp.toLp 2 ![(x.re • (u:ℂ)).re,(x.re • (u:ℂ)).im,x.im]

/-- The equatorial component of a cylindrical point. -/
theorem horiz (u : Circle) (x : ℂ) : hor (pack u x) = x.re • (u:ℂ) := by
  exact Complex.re_add_im (x.re • (u:ℂ))

/-- The vertical component of a cylindrical point. -/
theorem vert (u : Circle) (x : ℂ) : pack u x 2 = x.im := rfl

/-- Compatibility with the cylindrical parameterization of a moving graph. -/
theorem point_pack (t : ℝ) (x : ℂ) : point t x = pack (Circle.exp t) x := by
  rw [point_eq]
  ext j
  fin_cases j <;> simp [pack,cylPoint,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]

/-- Joint continuity independent of any discontinuous choice of argument. -/
theorem pack_cont : Continuous (fun q : Circle × ℂ => pack q.1 q.2) := by
  unfold pack
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

/-- Radius and height of a spatial point. -/
def back (p : Space) : ℂ := (‖hor p‖ : ℂ) + ↑(p 2) * Complex.I

/-- Continuity includes the axis. -/
theorem back_cont : Continuous back := by unfold back hor; fun_prop

/-- Recovery of the half-plane coordinate. -/
theorem back_pack (u : Circle) (hx : 0 ≤ x.re) : back (pack u x) = x := by
  rw [back,horiz,vert,norm_smul,Circle.norm_coe,mul_one,Real.norm_of_nonneg hx,Complex.re_add_im]

/-- Positive radius restores full injectivity. -/
theorem pack_inj {v w : Circle} (hx : 0 < x.re) (hy : 0 < y.re)
    (h : pack v x = pack w y) : v = w ∧ x = y := by
  have eq : x = y := (back_pack v hx.le).symm.trans ((congrArg back h).trans (back_pack w hy.le))
  subst y
  have k := congrArg hor h
  rw [horiz,horiz] at k
  exact ⟨Subtype.ext (smul_right_injective ℂ hx.ne' k),rfl⟩

/-- Every point off the axis has a unique representative with positive radius. -/
theorem represent {p : Space} (h : hor p ≠ 0) :
    ∃ v : Circle, 0 < (back p).re ∧ pack v (back p) = p := by
  let v : Circle := ⟨‖hor p‖⁻¹ • hor p,show _ ∈ sphere (0:ℂ) 1 by
    rw [mem_sphere,dist_zero_right,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)⟩
  have he : (back p).re = ‖hor p‖ := by simp [back]
  refine ⟨v,he.symm ▸ norm_pos_iff.mpr h,?_⟩
  have eq : (back p).re • (v:ℂ) = hor p := by
    rw [he]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _
  unfold pack
  rw [eq]
  ext i
  fin_cases i <;> simp [hor,back]

/-- Meridian coordinates of the moving graph depend only on its two angles. -/
theorem same (e : EmbeddedTorus R z) (a : ℝ)
    (h : Circle.exp t = Circle.exp u) : sectionAt R z (a,t) = sectionAt R z (a,u) := by
  have w : Function.Periodic (fun b => sectionAt R z (a,b)) (2*π) := by
    intro b
    simp [sectionAt,e.per_φ_R,e.per_φ_z]
  obtain ⟨k,rfl⟩ := Circle.exp_eq_exp.mp h
  exact (w.int_mul k) u

/-- Radius of the labelled boundary. -/
theorem radius (R z : ℝ → ℝ → ℝ) (a t : ℝ) : (sectionAt R z (a,t)).re = R a t := by
  simp [sectionAt]

end Solid
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
