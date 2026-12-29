/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSolidAssembly
public import PlasmaLean.Design.CircularMovingGraphSolidSection

/-! # Identification of the whole trapped region with the open solid torus -/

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

open TauCeti

/-- Parameters of the open solid torus. -/
def inside : Set SolidTorus := {p | ‖(p.1 : ℂ)‖ < 1}

/-- Every parameter is either interior or on the distinguished torus. -/
theorem split (p : SolidTorus) :
    p ∈ inside ∨ p ∈ range SolidTorus.boundaryInclusion := by
  rw [SolidTorus.range_boundaryInclusion]
  exact (mem_closedBall_zero_iff.mp p.1.property).lt_or_eq

/-- The open solid torus is path connected. -/
theorem connected : IsPathConnected inside := by
  let : PathConnectedSpace (ball (0:ℂ) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_ball zero_lt_one)
  let f := fun p : ball (0:ℂ) 1 × Circle =>
    ((⟨p.1,ball_subset_closedBall p.1.property⟩,p.2) : SolidTorus)
  have eq : inside = range f := by
    apply Subset.antisymm
    · rintro ⟨x,t⟩ h
      exact ⟨(⟨x,mem_ball_zero_iff.mpr h⟩,t),rfl⟩
    rintro _ ⟨⟨x,t⟩,rfl⟩
    exact mem_ball_zero_iff.mp x.property
  rw [eq]
  exact isPathConnected_range (by unfold f; fun_prop)

namespace Sweep

variable (d : Sweep R z)

/-- The image of the parameter boundary is exactly the embedded surface. -/
theorem rim_range (e : EmbeddedTorus R z) :
    d.place '' range SolidTorus.boundaryInclusion = range (torusMap R z) := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨⟨v,w⟩,rfl⟩,rfl⟩
    obtain ⟨a,rfl⟩ := Circle.exp_surjective v
    obtain ⟨t,rfl⟩ := Circle.exp_surjective w
    exact ⟨(a,t),(d.boundary_label e a t).symm⟩
  rintro _ ⟨⟨a,t⟩,rfl⟩
  exact ⟨_,mem_range_self (Circle.exp a,Circle.exp t),d.boundary_label e a t⟩

/-- No point with an interior parameter can lie on the surface. -/
theorem disjoint (e : EmbeddedTorus R z) (pr : ∀ a t, 0 < R a t) :
    d.place '' inside ⊆ (range (torusMap R z))ᶜ := by
  rw [← d.rim_range e,SolidTorus.range_boundaryInclusion]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  obtain rfl := d.place_inj pr he
  exact (show ‖(y.1 : ℂ)‖ < 1 from hx).ne hy

/-- The disk filling covers every point of the trapped component. -/
theorem cover (e : EmbeddedTorus R z) (pr : ∀ a t, 0 < R a t)
    (cp : IsCompact (closure (core R z))) : core R z ⊆ d.place '' inside := by
  intro p hp
  obtain ⟨v,pv,hv⟩ := represent (off_axis e pr cp (subset_closure hp))
  obtain ⟨t,rfl⟩ := angle_surjective v
  obtain ⟨x,hx,q⟩ := cut_inside e pr cp d t (show back p ∈ cut R z (Circle.exp t)
    from ⟨pv,hv.symm ▸ hp⟩)
  let b : SolidTorus := ((d.adjust t).symm ⟨x,hx⟩,Circle.exp t)
  have he : d.place b = p := by
    unfold b
    rw [d.at_angle,(d.adjust t).apply_symm_apply]
    exact (congrArg (pack _) q).trans hv
  refine ⟨b,?_,he⟩
  refine (split b).resolve_right fun h => ?_
  have w : p ∈ range (torusMap R z) := by
    rw [← d.rim_range e]
    exact ⟨b,h,he⟩
  exact pathComponentIn_subset hp w

/-- The trapped component is exactly the open solid torus. -/
theorem exact_image (e : EmbeddedTorus R z) (pr : ∀ a t, 0 < R a t)
    (cp : IsCompact (closure (core R z))) (ne : (core R z).Nonempty) :
    d.place '' inside = core R z := by
  obtain ⟨p,hp⟩ := ne
  exact Subset.antisymm (absorb hp (d.cover e pr cp hp)
    (connected.image d.place_cont) (d.disjoint e pr)) (d.cover e pr cp)

end Sweep

end Solid
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
