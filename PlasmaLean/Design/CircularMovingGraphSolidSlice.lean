/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSolidBoundary

/-! # A moving planar meridian of the cylindrical torus -/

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

/-- Radius and height as one planar coordinate. The second argument is azimuth. -/
def sectionAt (R z : ℝ → ℝ → ℝ) (p : Plane) : ℂ :=
  (R p.1 p.2 : ℂ) + (z p.1 p.2 : ℂ) * Complex.I

/-- Embed a meridional plane into physical space. -/
def point (t : ℝ) (x : ℂ) : Space :=
  x.re • circle t + x.im • coordVec 2

/-- Cylindrical coordinates give the same point. -/
theorem point_eq (t : ℝ) (x : ℂ) : point t x = cylPoint x.re t x.im := by
  ext j
  fin_cases j <;> simp [point,circle,cylPoint,coordVec]

/-- The surface map is recovered from its moving meridian. -/
theorem surface (R z : ℝ → ℝ → ℝ) (p : Plane) :
    point p.2 (sectionAt R z p) = torusMap R z p := by
  simp [point_eq,sectionAt,Forms.torusMap]

/-- The meridian is periodic in the short label. -/
theorem periodic (e : EmbeddedTorus R z) (t : ℝ) :
    Function.Periodic (fun a => sectionAt R z (a,t)) (2*π) := by
  intro a
  simp [sectionAt,e.per_θ_R,e.per_θ_z]

/-- The meridian closes up after one azimuthal turn with its labels intact. -/
theorem closed (e : EmbeddedTorus R z) (a : ℝ) :
    sectionAt R z (a,2*π) = sectionAt R z (a,0) := by
  simp only [sectionAt]
  rw [←zero_add (2*π),e.per_φ_R,e.per_φ_z]

/-- Coinciding points in the same meridian agree modulo one turn. -/
theorem short_eq (e : EmbeddedTorus R z) {a b t : ℝ}
    (h : sectionAt R z (a,t) = sectionAt R z (b,t)) :
    ∃ k : ℤ, b = a + k * (2*π) := by
  have eq : torusMap R z (a,t) = torusMap R z (b,t) := by
    rw [← surface,← surface,h]
  obtain ⟨k,m,sh⟩ := e.injective _ _ eq
  exact ⟨k,by simpa [mul_comm] using congrArg Prod.fst sh⟩

/-- Joint smoothness of the family of planar curves. -/
theorem section_smooth (e : EmbeddedTorus R z) : ContDiff ℝ 2 (sectionAt R z) :=
  (Complex.ofRealCLM.contDiff.comp e.contDiff_R).add
    ((Complex.ofRealCLM.contDiff.comp e.contDiff_z).mul contDiff_const)

/-- Physical coordinates are smooth in the planar position and azimuth. -/
theorem point_smooth : ContDiff ℝ 2 (fun p : ℂ × ℝ => point p.2 p.1) := by
  refine ((Complex.reCLM.contDiff.comp contDiff_fst).smul
    (show ContDiff ℝ 2 (fun p : ℂ × ℝ => circle p.2) by unfold circle; fun_prop)).add
    ((Complex.imCLM.contDiff.comp contDiff_fst).smul contDiff_const)

/-- Every meridional derivative in the short direction is nonzero. -/
theorem regular (e : EmbeddedTorus R z) (p : Plane) :
    fderiv ℝ (sectionAt R z) p (1,0) ≠ 0 := by
  intro he
  let F := fun q : Plane => (sectionAt R z q, q.2)
  have hd := ((section_smooth e).differentiable (by norm_num) p).hasFDerivAt.prodMk
    (hasFDerivAt_snd (𝕜 := ℝ))
  have de := (point_smooth.differentiable (by norm_num) (F p)).hasFDerivAt.comp p hd
  have eq : torusMap R z = (fun x : ℂ × ℝ => point x.2 x.1) ∘ F :=
    funext fun x => (surface R z x).symm
  have k : fderiv ℝ (torusMap R z) p (1,0) = 0 := by
    rw [eq,de.fderiv]
    simp [he]
    exact map_zero _
  have q := e.immersion p (k.trans (map_zero _).symm)
  exact one_ne_zero (show (1 : ℝ) = 0 from congrArg Prod.fst q)

end Solid
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
