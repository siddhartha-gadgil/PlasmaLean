/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEndpointFaces

/-! # A uniform displacement tolerance for both pressure cells -/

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


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {T S Φ : Space ≃ₜ Space}


namespace Endpoint

theorem inner_retreat (i : CurvedFace) (oi : i.Outward (core i.R i.z))
    (cp : IsCompact (closure (core i.R i.z))) : Retreat (core i.R i.z) := by
  obtain ⟨X,c,x,_⟩ := carrier i (-1) isClosed_empty (by simp)
  exact (x.inside c.continuous oi).retreat c cp

theorem middle_retreat (i o : CurvedFace) (oi : i.Outward (core i.R i.z))
    (oo : o.Outward (core o.R o.z)) (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (cp : IsCompact (closure (core o.R o.z))) :
    Retreat (core o.R o.z \ core i.R i.z) := by
  have dis : Disjoint (range i.toTestFace.map) (range o.toTestFace.map) := by
    have k : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
      rw [i.closure_core_eq oi]
      exact subset_union_right
    exact disjoint_left.mpr fun _ hx => pathComponentIn_subset (nest (k hx))
  obtain ⟨X,cx,xi,xo⟩ := carrier i 1 o.emb.periodicTorus.isCompact_range_torusMap.isClosed
    dis.symm
  obtain ⟨Y,cy,yo,yi⟩ := carrier o (-1) i.emb.periodicTorus.isCompact_range_torusMap.isClosed
    dis
  have hi : Carries i (X+Y) 1 := by simpa using xi.add (zero_carrier yi)
  have ho : Carries o (X+Y) (-1) := by simpa using (zero_carrier xo).add yo
  have c := cx.add cy
  exact ((ho.inside c.continuous oo).inter (hi.outside c.continuous oi)).retreat c
    (cp.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left))

/-- The tolerance is chosen before either material map and works for all
closed tests. Larger derivatives of the slip do not require readjustment. -/
structure Radius (v : TraceVacuum l j A M G F) (δ : ℝ) : Prop where
  inner : ∀ T, Slip (core v.R v.z) δ T →
    Relation.EqvGen (Step (core v.R v.z)) id ⇑T
  middle : ∀ S, Slip (core v.S v.w \ core v.R v.z) δ S →
    Relation.EqvGen (Step (core v.S v.w \ core v.R v.z)) id ⇑S

include u in
theorem radius : ∃ δ > (0:ℝ), Radius v δ := by
  have x := (inner_retreat i u.ref.oi u.ref.dom.ci).move u.reg
  have y := (middle_retreat i o u.ref.oi u.ref.oo u.ref.nest u.ref.dom.co).move u.reg
  rw [u.inner] at x
  rw [image_sdiff Ψ.injective,u.outer,u.inner] at y
  obtain ⟨δ,pδ,h⟩ := x.connect (inner_side v).cp
  obtain ⟨ε,pε,k⟩ := y.connect (middle_side u).cp
  exact ⟨min δ ε,lt_min pδ pε,
    fun T a => h T (a.mono (min_le_left _ _)),fun S d => k S (d.mono (min_le_right _ _))⟩

end Endpoint

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
