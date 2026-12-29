/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressStable

/-! # Ambient displacement tests distinguish continuous pressure differences -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Stress
open Audit


variable {i : CurvedFace} {Ψ : Space ≃ₜ Space} {g : Label}

/-- The angular chart is closed. Continuous densities vanishing as integrals
of nonnegative functions vanish on the complete parameter cell. -/
theorem cell_zero (c : Continuous g) (p : ∀ z ∈ angularCell, 0 ≤ g z)
    (e : (∫ z, g z ∂cellMeasure) = 0) : ∀ z ∈ angularCell, g z = 0 := by
  have m : cellMeasure = (volume : Measure Plane).restrict angularCell := by
    rw [cellMeasure,Measure.restrict_congr_set Ioc_ae_eq_Icc,Measure.prod_restrict,
      Measure.volume_eq_prod ℝ ℝ]
    rfl
  have ae : ∀ᵐ z ∂cellMeasure, 0 ≤ g z := by
    rw [m]
    exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono p
  have b := (integral_eq_zero_iff_of_nonneg_ae ae (cell_integrable c)).mp e
  rw [m] at b
  exact Measure.eqOn_of_ae_eq b c.continuousOn continuousOn_const (by
    rw [angularCell,interior_prod_eq,interior_Icc,closure_prod_eq,closure_Ioo two_pi_pos.ne])

/-- A sheet load descends to the embedded face when coinciding surface
points give the same scalar. -/
def Descends (i : CurvedFace) (g : Label) :=
  ∀ p q, i.toTestFace.map p = i.toTestFace.map q → g p = g q

def boundary (Ψ : Space ≃ₜ Space) (i : CurvedFace) (d h : Label) : ℝ :=
  ∫ z, movedArea Ψ i z * (d z * h z) ∂cellMeasure

/-- Localize in space, using compactness to exclude opposite signs on
other representatives in the angular square. -/
theorem sign_patch (r : RegularMove Ψ) (c : Continuous g) (d : Descends i g) {z : Plane}
    (p : 0 < g z) :
    ∃ φ : Space → ℝ, ContDiff ℝ 1 φ ∧ φ (movedPoint Ψ i z) = 1 ∧
      ∀ x ∈ angularCell, 0 ≤ g x * φ (movedPoint Ψ i x) := by
  let K := angularCell ∩ {x | g x ≤ 0}
  have m : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le c continuous_const)
  have t := (m.image (r.point_smooth i).continuous).isClosed.isOpen_compl
  have h : movedPoint Ψ i z ∈ (movedPoint Ψ i '' K)ᶜ := by
    rintro ⟨x,hx,e⟩
    have u : i.toTestFace.map x = i.toTestFace.map z := Ψ.injective e
    exact p.not_ge ((d x z u) ▸ hx.2)
  obtain ⟨δ,a,b⟩ := Metric.isOpen_iff.mp t _ h
  let φ : ContDiffBump (movedPoint Ψ i z) := ⟨δ/2,δ,half_pos a,half_lt_self a⟩
  refine ⟨φ,φ.contDiff (n := 1),φ.one_of_mem_closedBall (Metric.mem_closedBall_self
    (half_pos a).le),?_⟩
  intro x hx
  by_cases q : 0 ≤ g x
  · exact mul_nonneg q φ.nonneg
  have e : φ.rOut ≤ dist (movedPoint Ψ i x) (movedPoint Ψ i z) :=
    not_lt.mp fun v => b (Metric.mem_ball.mpr v) (mem_image_of_mem _ ⟨hx,(lt_of_not_ge q).le⟩)
  rw [φ.zero_of_le_dist e,mul_zero]

/-- The normal work on all ambient C¹ vector tests determines a continuous
sheet load pointwise. -/
theorem boundary_zero (r : RegularMove Ψ) (c : Continuous g) (d : Descends i g)
    (e : ∀ Y : Space → Space, ContDiff ℝ 1 Y → boundary Ψ i g (Audit.component Ψ i Y) = 0) :
    ∀ z, g z = 0 := by
  intro z
  obtain ⟨q,m,v⟩ := i.tube_cell 0 z
  have a : i.toTestFace.map q = i.toTestFace.map z := by
    simpa [CurvedFace.tube,CurvedFace.ray] using v
  rw [← d q z a]
  by_contra n
  let w := g q • movedNormal Ψ i q
  let f : Label := fun x => g x * ⟪w,movedNormal Ψ i x⟫
  have k : Continuous f := c.mul (continuous_const.inner (r.normal_smooth i).continuous)
  have s : Descends i f := by
    intro x y h
    simp only [f,d x y h,movedNormal_descends Ψ i x y h]
  have p : 0 < f q := by
    simpa [f,w,real_inner_smul_left,real_inner_self_eq_norm_sq,r.normal_unit]
      using mul_self_pos.mpr n
  obtain ⟨φ,b,j,h⟩ := sign_patch r k s p
  have u : (∫ x, movedArea Ψ i x * (f x * φ (movedPoint Ψ i x)) ∂cellMeasure) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) (e (fun y => φ y • w) (b.smul contDiff_const))
    filter_upwards with x
    rw [Audit.component,real_inner_smul_left]
    unfold f
    ring
  have b := cell_zero ((r.area_smooth i).continuous.mul
    (k.mul (b.continuous.comp (r.point_smooth i).continuous)))
    (fun x hx => mul_nonneg (r.area_pos i x).le (h x hx)) u q m
  change movedArea Ψ i q * (f q * φ (movedPoint Ψ i q)) = 0 at b
  rw [j,mul_one] at b
  exact (mul_pos (r.area_pos i q) p).ne' b

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
