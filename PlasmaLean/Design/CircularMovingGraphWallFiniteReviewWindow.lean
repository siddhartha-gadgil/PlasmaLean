/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewNormal

/-! # Linear displacement from a prescribed smooth scalar cutoff -/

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

namespace Custom

variable {Ψ : Space ≃ₜ Space} {i : CurvedFace}

structure Collar (Ψ : Space ≃ₜ Space) (i : CurvedFace) extends Normal Ψ i where
  window : ℝ → ℝ
  good : Window width window

namespace Collar

variable (L : Collar Ψ i)

def band : Set Space := L.toNormal.band

/-- Only these normals affect the derivative bound. -/
def active : Set Space := tube Ψ i '' (tsupport L.window ×ˢ angularCell)

theorem subset : L.active ⊆ L.band :=
  image_mono (prod_mono (L.good.supp.trans Ioo_subset_Icc_self) (Subset.refl _))

theorem compact (h : RegularMove Ψ) : IsCompact L.active := by
  have k := isCompact_Icc.of_isClosed_subset (isClosed_tsupport L.window)
    (L.good.supp.trans Ioo_subset_Icc_self)
  exact (k.prod (isCompact_Icc.prod isCompact_Icc)).image (tube_smooth h i).continuous

theorem charts : L.active ⊆ patches Ψ i L.width := by
  rintro _ ⟨⟨r,p⟩,⟨hr,_⟩,rfl⟩
  exact L.localInverse r (abs_lt.mpr (L.good.supp hr)) p

/-- The periodic cell suffices for every normal ray. -/
theorem ray_mem {r : ℝ} (hr : |r| ≤ L.width) (p : Plane) :
    tube Ψ i (r,p) ∈ L.band := by
  obtain ⟨q,hq,he⟩ := tube_cell' Ψ i p
  exact ⟨(r,q),⟨abs_le.mp hr,hq⟩,he r⟩

/-- The linear lift is defined by a coordinate choice, immaterial for periodic heights. -/
def lift : Label →ₗ[ℝ] (Space → Space) := by
  classical
  let Has := fun x => ∃ z : BoxPoint, |z.1| ≤ L.width ∧ tube Ψ i z = x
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
theorem evaluate {f : Label} (hf : Periodic f) (z : BoxPoint) (hz : |z.1| ≤ L.width) :
    L.lift f (tube Ψ i z) = f z.2 • (L.window z.1 • movedNormal Ψ i z.2) := by
  classical
  have e : ∃ x : BoxPoint, |x.1| ≤ L.width ∧ tube Ψ i x = tube Ψ i z := ⟨z,hz,rfl⟩
  obtain ⟨hr,hq⟩ := L.unique _ _ e.choose_spec.1 hz e.choose.2 z.2 e.choose_spec.2
  simp only [lift,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left e]
  rw [hr, i.descends hf.first hf.second _ _ hq,movedNormal_descends Ψ i _ _ hq]

theorem inactive {f : Label} (hf : Periodic f) {x : Space} (hx : x ∉ L.active) :
    L.lift f x = 0 := by
  classical
  by_cases e : ∃ z : BoxPoint, |z.1| ≤ L.width ∧ tube Ψ i z = x
  · obtain ⟨⟨r,p⟩,hr,rfl⟩ := e
    have z : L.window r = 0 := by
      by_contra nz
      obtain ⟨q,hq,he⟩ := tube_cell' Ψ i p
      exact hx ⟨(r,q),⟨subset_closure nz,hq⟩,he r⟩
    rw [L.evaluate hf _ hr]
    simp [z]
  simp only [lift,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_right e]

theorem outside {f : Label} (hf : Periodic f) {x : Space} (hx : x ∉ L.band) :
    L.lift f x = 0 := L.inactive hf (fun k => hx (L.subset k))

theorem plateau {f : Label} (hf : Periodic f) (p : Plane) :
    ∀ᶠ r : ℝ in 𝓝 0, L.lift f (tube Ψ i (r,p)) = f p • movedNormal Ψ i p := by
  filter_upwards [L.good.near,Ioo_mem_nhds (neg_lt_zero.mpr L.pos) L.pos] with r hr h
  rw [L.evaluate hf _ (abs_lt.mpr h).le]
  simp [hr]

end Collar

end Custom
end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
