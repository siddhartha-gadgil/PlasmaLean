/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditStrip

/-! # The fixed linear cutoff lift on a Euclidean normal collar -/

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
namespace WallPath.Nonlinear

namespace Audit
open FiniteLift WallVacuum

variable {Ψ : Space ≃ₜ Space} {i o : CurvedFace} {O W : Set Space} {a d : ℝ}

/-- Both the tube and its cutoff are chosen before specifying any height. -/
structure Collar (Ψ : Space ≃ₜ Space) (i : CurvedFace) where
  radius : ℝ
  window : ContDiffBump (0:ℝ)
  small : window.rOut < radius
  sep : Separated Ψ i radius
  charts : tube Ψ i '' cellBand window.rOut ⊆ patches Ψ i radius

namespace Collar

variable (L : Collar Ψ i)

/-- The closed supporting band, including the rim where the cutoff is zero. -/
def band : Set Space := tube Ψ i '' cellBand L.window.rOut

/-- The band is compact and lies inside the injectivity range. -/
theorem compact (h : RegularMove Ψ) : IsCompact L.band :=
  (compact_cellBand _).image (tube_smooth h i).continuous

/-- The periodic cell suffices for every normal ray. -/
theorem ray_mem {r : ℝ} (hr : |r| ≤ L.window.rOut) (p : Plane) :
    tube Ψ i (r,p) ∈ L.band := by
  obtain ⟨q,hq,he⟩ := tube_cell' Ψ i p
  exact ⟨(r,q),⟨abs_le.mp hr,hq⟩,he r⟩

/-- The centre of each ray is contained in the band. -/
theorem sheet : range (movedPoint Ψ i) ⊆ L.band := by
  rintro _ ⟨p,rfl⟩
  rw [← tube_zero]
  exact L.ray_mem (by simpa using L.window.rOut_pos.le) p

/-- The linear lift is defined by a coordinate choice, immaterial for periodic heights. -/
def lift : Label →ₗ[ℝ] (Space → Space) := by
  classical
  let Has := fun x => ∃ z : BoxPoint, |z.1| < L.radius ∧ tube Ψ i z = x
  let T := fun (f : Label) (z : BoxPoint) => f z.2 • (L.window z.1 • movedNormal Ψ i z.2)
  let F := fun (f : Label) (x : Space) => if h : Has x then T f h.choose else 0
  exact
    { toFun := F
      map_add' := by
        intro f g
        funext x
        by_cases hx : Has x <;> simp [F,T,hx,add_smul]
      map_smul' := by
        intro c f
        funext x
        by_cases hx : Has x <;> simp [F,T,hx,smul_smul,mul_assoc] }

/-- Exact collar formula throughout the injectivity range. -/
theorem evaluate {f : Label} (hf : Periodic f) (z : BoxPoint) (hz : |z.1| < L.radius) :
    L.lift f (tube Ψ i z) = f z.2 • (L.window z.1 • movedNormal Ψ i z.2) := by
  classical
  have e : ∃ x : BoxPoint, |x.1| < L.radius ∧ tube Ψ i x = tube Ψ i z := ⟨z,hz,rfl⟩
  obtain ⟨hr,hq⟩ := L.sep _ _ e.choose_spec.1 hz e.choose.2 z.2 e.choose_spec.2
  simp only [lift,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left e]
  rw [hr, i.descends hf.first hf.second _ _ hq,movedNormal_descends Ψ i _ _ hq]

/-- The operator has no tails outside the band. -/
theorem outside {f : Label} (hf : Periodic f) {x : Space} (hx : x ∉ L.band) :
    L.lift f x = 0 := by
  classical
  by_cases e : ∃ z : BoxPoint, |z.1| < L.radius ∧ tube Ψ i z = x
  · obtain ⟨⟨r,p⟩,hr,rfl⟩ := e
    have z : L.window r = 0 := by
      by_contra nz
      have m : r ∈ ball (0:ℝ) L.window.rOut := L.window.support_eq ▸
        (show r ∈ Function.support L.window from nz)
      rw [mem_ball,Real.dist_eq,sub_zero] at m
      exact hx (L.ray_mem m.le p)
    rw [L.evaluate hf _ hr]
    simp [z]
  simp only [lift,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_right e]

/-- In the smaller band the operator is constant along each normal ray. -/
theorem plateau {f : Label} (hf : Periodic f) {r : ℝ} (hr : |r| ≤ L.window.rIn) (p : Plane) :
    L.lift f (tube Ψ i (r,p)) = f p • movedNormal Ψ i p := by
  have h := L.window.one_of_mem_closedBall (x := r) (by simpa [mem_closedBall,Real.dist_eq] using hr)
  rw [L.evaluate hf _ (hr.trans_lt (L.window.rIn_lt_rOut.trans L.small))]
  simp [h]

end Collar

/-- Fit a closed supporting band in an arbitrary prescribed open neighbourhood. -/
theorem collar (h : RegularMove Ψ) (i : CurvedFace) (op : IsOpen O)
    (hi : range (movedPoint Ψ i) ⊆ O) :
    ∃ L : Collar Ψ i, L.band ⊆ O := by
  obtain ⟨a,pa,sep⟩ := separated h i
  obtain ⟨b,pb,near⟩ := (compact_surface Ψ i).exists_cthickening_subset_open
    (op.inter isOpen_interior) (subset_inter hi (sheet_patches h i pa))
  let d := min (a/2) b
  have pd : 0 < d := lt_min (half_pos pa) pb
  have da : d < a := (min_le_left _ _).trans_lt (half_lt_self pa)
  have sub : tube Ψ i '' cellBand d ⊆ O ∩ interior (patches Ψ i a) := by
    rintro _ ⟨⟨r,p⟩,⟨hr,_⟩,rfl⟩
    apply near
    apply mem_cthickening_of_dist_le _ _ _ _ (mem_range_self p)
    rw [dist_eq_norm,tube,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,h.normal_unit,mul_one]
    exact (abs_le.mpr hr).trans (min_le_right _ _)
  exact ⟨⟨a,⟨d/2,d,half_pos pd,half_lt_self pd⟩,da,sep,
    fun _ hx => interior_subset (sub hx).2⟩,fun _ hx => (sub hx).1⟩

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
