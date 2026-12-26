/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallNormalRegular
public import PlasmaLean.Design.CircularStackSmoothGreen

/-! # A meridional transverse direction with unit normal component -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
open Fields Forms Real Contract CoilControl.SmoothBoundary
open scoped RealInnerProductSpace

variable (i : CurvedFace)

/-- Azimuthal angular velocity of the unit normal. -/
def normalRate (q : Plane) := (cos q.2 * i.N q 1 - sin q.2 * i.N q 0) / i.R q.1 q.2

/-- Subtract the coordinate tangent carrying the azimuthal motion. -/
def meridional (q : Plane) := i.N q - fderiv ℝ i.toTestFace.map q (0,i.normalRate q)

/-- Radial component of the transverse motion. -/
def meridionalR (q : Plane) := cos q.2 * i.meridional q 0 + sin q.2 * i.meridional q 1

/-- Vertical component of the transverse motion. -/
def meridionalZ (q : Plane) := i.meridional q 2

theorem meridional_normal (q : Plane) : ⟪i.meridional q,i.N q⟫ = 1 := by
  rw [meridional,inner_sub_left,i.normal,real_inner_self_eq_norm_sq,i.unit]
  norm_num

theorem meridional_azimuth (pos : ∀ x y, 0 < i.R x y) (q : Plane) :
    cos q.2 * i.meridional q 1 - sin q.2 * i.meridional q 0 = 0 := by
  obtain ⟨x,y⟩ := q
  have e : fderiv ℝ i.toTestFace.map (x,y) (0,i.normalRate (x,y)) =
      i.normalRate (x,y) • fderiv ℝ (torusMap i.R i.z) (x,y) (0,1) := by
    rw [← map_smul]
    simp [TestFace.map]
  unfold meridional
  rw [e,i.emb.toPeriodicC2Torus.fderiv_torusMap_φ]
  simp [normalRate]
  have h := (pos x y).ne'
  field_simp
  linear_combination i.R x y * (i.N (x,y) 0 * sin y - i.N (x,y) 1 * cos y) * (sin_sq_add_cos_sq y)

theorem meridional_eq (pos : ∀ x y, 0 < i.R x y) (q : Plane) :
    i.meridional q = cylPoint (i.meridionalR q) q.2 (i.meridionalZ q) := by
  have h := i.meridional_azimuth pos q
  ext j
  fin_cases j <;> simp [cylPoint,meridionalR,meridionalZ]
  · linear_combination -i.meridional q 0 * (sin_sq_add_cos_sq q.2) - sin q.2 * h
  · linear_combination -i.meridional q 1 * (sin_sq_add_cos_sq q.2) + cos q.2 * h

private theorem radial_smooth {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun q : Plane => i.R q.1 q.2) := by
  have e : (fun q : Plane => i.R q.1 q.2) = fun q : Plane =>
      cos q.2 * i.toTestFace.map q 0 + sin q.2 * i.toTestFace.map q 1 := by
    funext q
    simp [TestFace.map,torusMap,cylPoint]
    linear_combination -i.R q.1 q.2 * (sin_sq_add_cos_sq q.2)
  rw [e]
  have c (j : Fin 3) : ContDiff ℝ n (fun q => i.toTestFace.map q j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp i.ak.contDiff
  exact (contDiff_snd.cos.mul (c 0)).add (contDiff_snd.sin.mul (c 1))

theorem normalRate_smooth (pos : ∀ x y, 0 < i.R x y) {n : WithTop ℕ∞} :
    ContDiff ℝ n i.normalRate := by
  have c (j : Fin 3) : ContDiff ℝ n (fun q => i.N q j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp i.normal_analytic.contDiff
  exact ((contDiff_snd.cos.mul (c 1)).sub (contDiff_snd.sin.mul (c 0))).div
    i.radial_smooth (fun q => (pos q.1 q.2).ne')

theorem meridional_smooth (pos : ∀ x y, 0 < i.R x y) {n : WithTop ℕ∞} :
    ContDiff ℝ n i.meridional :=
  i.normal_analytic.contDiff.sub (i.ak.fderiv.contDiff.clm_apply
    (contDiff_const.prodMk (i.normalRate_smooth pos)))

theorem meridionalR_smooth (pos : ∀ x y, 0 < i.R x y) {n : WithTop ℕ∞} :
    ContDiff ℝ n i.meridionalR := by
  have c (j : Fin 3) : ContDiff ℝ n (fun q => i.meridional q j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (i.meridional_smooth pos)
  exact (contDiff_snd.cos.mul (c 0)).add (contDiff_snd.sin.mul (c 1))

theorem meridionalZ_smooth (pos : ∀ x y, 0 < i.R x y) {n : WithTop ℕ∞} :
    ContDiff ℝ n i.meridionalZ :=
  (EuclideanSpace.proj (𝕜 := ℝ) 2).contDiff.comp (i.meridional_smooth pos)

theorem normalRate_periodic : Periodic i.normalRate := by
  have h := i.emb.periodicTorus
  constructor
  · intro x y
    have e := i.per _ h.torusMap_add_θ (x,y)
    simp at e
    simp [normalRate,e,h.per_θ_R]
  · intro x y
    have e := i.per _ h.torusMap_add_φ (x,y)
    simp at e
    simp [normalRate,e,h.per_φ_R]

private theorem meridional_period {d : Plane}
    (per : ∀ q, i.toTestFace.map (q+d) = i.toTestFace.map q)
    (q : Plane) (eq : i.normalRate (q+d) = i.normalRate q) :
    i.meridional (q+d) = i.meridional q := by
  unfold meridional
  rw [i.per d per q,eq,← fderiv_comp_add_right,funext per]

theorem meridional_first (x y : ℝ) :
    i.meridional (x+2*π,y) = i.meridional (x,y) := by
  simpa using i.meridional_period i.emb.periodicTorus.torusMap_add_θ (x,y)
    (by simpa using i.normalRate_periodic.first x y)

theorem meridional_second (x y : ℝ) :
    i.meridional (x,y+2*π) = i.meridional (x,y) := by
  simpa using i.meridional_period i.emb.periodicTorus.torusMap_add_φ (x,y)
    (by simpa using i.normalRate_periodic.second x y)

theorem meridionalR_periodic : Periodic i.meridionalR := by
  constructor <;> intro x y <;> simp [meridionalR,i.meridional_first,i.meridional_second]

theorem meridionalZ_periodic : Periodic i.meridionalZ := by
  constructor <;> intro x y <;> simp [meridionalZ,i.meridional_first,i.meridional_second]

end PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
