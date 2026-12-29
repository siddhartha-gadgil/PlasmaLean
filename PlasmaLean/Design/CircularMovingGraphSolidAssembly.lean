/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSolidPolar

/-! # An embedded solid torus with the given boundary labels -/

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

namespace Sweep

variable (d : Sweep R z)

/-- Assemble the corrected planar family in physical coordinates. -/
def place (p : TauCeti.SolidTorus) : Space :=
  pack p.2 (d.base (label p.2) (d.adjust (label p.2) p.1))

/-- The disk filling is independent of the representative at the seam. -/
theorem at_angle (t : Turn) (x : Disk) :
    d.place (x,Circle.exp t) = pack (Circle.exp t) (d.base t (d.adjust t x)) := by
  let u := label (Circle.exp t)
  refine congrArg (pack (Circle.exp t)) (show d.base u (d.adjust u x) = _ from ?_)
  rcases angle_eq (t := u) (u := t) (exp_label _) with r|⟨r,s⟩|⟨r,s⟩
  · rw [show u = t from Subtype.ext r]
  · rw [show u = first from Subtype.ext r,show t = last from Subtype.ext s]
    exact (d.seam x).symm
  rw [show u = last from Subtype.ext r,show t = first from Subtype.ext s]
  exact d.seam x

/-- The quotient topology of the angle gives joint continuity. -/
theorem place_cont : Continuous d.place := by
  have q : IsQuotientMap (fun p : Turn × Disk => ((p.2,Circle.exp p.1) : TauCeti.SolidTorus)) := by
    apply IsQuotientMap.of_surjective_continuous _ (by fun_prop)
    rintro ⟨x,v⟩
    exact ⟨(label v,x),Prod.ext rfl (exp_label v)⟩
  apply q.continuous_iff.mpr
  simp only [Function.comp_def,d.at_angle]
  exact pack_cont.comp ((show Continuous (fun p : Turn × Disk => Circle.exp p.1)
    by fun_prop).prodMk d.joint)

/-- The filled disks remain away from the axis. -/
theorem pos (pr : ∀ a t, 0 < R a t) (t : Turn) (x : Disk) :
    0 < (d.base t x).re := by
  apply positive _ _ _ x.property
  intro a
  rw [d.curve,radius]
  exact pr _ _

/-- No identifications inside the product, including at the seam. -/
theorem place_inj (pr : ∀ a t, 0 < R a t) : Function.Injective d.place := by
  rintro ⟨x,u⟩ ⟨y,v⟩ h
  obtain ⟨rfl,eq⟩ := pack_inj (d.pos pr (label u) (d.adjust _ x))
    (d.pos pr (label v) (d.adjust _ y)) h
  exact Prod.ext ((d.adjust (label u)).injective (Subtype.ext ((d.base _).injective eq))) rfl

/-- Agreement with the label of each point of the torus. -/
theorem boundary_label (e : EmbeddedTorus R z) (a t : ℝ) :
    d.place (TauCeti.SolidTorus.boundaryInclusion (Circle.exp a,Circle.exp t)) =
      torusMap R z (a,t) := by
  have bi : TauCeti.SolidTorus.boundaryInclusion (Circle.exp a,Circle.exp t) =
      (rim a,Circle.exp t) := Prod.ext
    (Subtype.ext (TauCeti.SolidTorus.coe_boundaryInclusion_fst _))
    (TauCeti.SolidTorus.boundaryInclusion_snd _)
  rw [bi]
  change pack (Circle.exp t) (d.base (label (Circle.exp t))
    (d.adjust (label (Circle.exp t)) (rim a))) = _
  rw [d.stays,← surface,point_pack]
  exact congrArg _ ((d.curve _ a).trans (same e a (exp_label _)))

end Sweep

end Solid
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
