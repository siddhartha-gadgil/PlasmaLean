/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFiniteFreeEquality

/-! # Arbitrary common lifts give the same regions and periods -/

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

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

namespace WallPath.Nonlinear.Audit
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ Φ χ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
    {P B V X Y Z : Space → Space} {f g : Label}

/-- Any two common lifts carry exactly the same flux constraints.
Only the equilibrium field must be globally solenoidal and in L².
There is no numerical size bound on the lifts. -/
theorem free_independent (u : WallData v H μ p q b i o U J D W Ψ C)
    (globalB : GlobalMagnetic (v.field H))
    (w : Motion i o Ψ W f g V Φ) (z : Motion i o Ψ W f g X χ) :
    FreeIndependent v H W Φ χ := by
  have ei : EqOn Φ χ (range (torusMap v.R v.z)) := by
    rw [← u.first]
    rintro _ ⟨x,rfl⟩
    rw [w.map.chart,z.map.chart,w.inner,z.inner]
  have eo : EqOn Φ χ (range (torusMap v.S v.w)) := by
    rw [← u.last]
    rintro _ ⟨x,rfl⟩
    rw [w.map.chart,z.map.chart,w.outer,z.outer]
  have ne : (core v.R v.z).Nonempty := ⟨_,u.pressure.2.1⟩
  have sub : core v.R v.z ⊆ core v.S v.w := subset_closure.trans v.nested
  have ic := image_core v.dom.inner v.dom.ci ne ei
  have oc := image_core v.dom.outer v.dom.co (ne.mono sub) eo
  have im : Φ '' (core v.S v.w \ core v.R v.z) = χ '' (core v.S v.w \ core v.R v.z) := by
    rw [image_sdiff Φ.injective,image_sdiff χ.injective,oc,ic]
  have ig : Φ '' (W \ core v.S v.w) = χ '' (W \ core v.S v.w) := by
    rw [gap_image w.map,gap_image z.map,oc]
  have c (Y : Space → Space) (cy : ContDiff ℝ 1 Y) : ContDiff ℝ 1 (discrepancy Φ χ Y) :=
    (pull_smooth w.map.smooth cy).sub (pull_smooth z.map.smooth cy)
  have a (Y) (d : ContDiff ℝ 1 Y) :=
    null_core u.reg u.ref.oi u.axis u.ref.dom.ci u.first u.inner w.map.smooth z.map.smooth ei (c Y d)
  have b' (Y) (d : ContDiff ℝ 1 Y) :=
    null_core u.reg u.ref.oo (u.ref.nest (subset_closure u.axis)) u.ref.dom.co
      u.last u.outer w.map.smooth z.map.smooth eo (c Y d)
  have mb (Y) (d : ContDiff ℝ 1 Y) :=
    (b' Y d).diff (a Y d) (c Y d) v.dom.co v.dom.oi.measurableSet sub
  have gb (Y) (d : ContDiff ℝ 1 Y) :=
    (BoundaryNull.wall (c Y d) (discrepancy_support w z Y)).diff (b' Y d) (c Y d)
      u.wall.cp v.dom.oo.measurableSet (subset_closure.trans u.gap)
  refine ⟨free_plasma w.map z.map (inner_side v) globalB ?_ ic a,
    free_plasma w.map z.map (middle_side u) globalB ?_ im mb,
    free_gap w.map z.map (outer_side u) globalB ?_ ig gb⟩
  · intro x hx
    simp [TraceVacuum.field,hx]
  · intro x hx
    simp [TraceVacuum.field,hx.1,hx.2]
  intro x hx
  have n : x ∉ core v.R v.z := fun h => hx.2 (sub h)
  simp [TraceVacuum.field,hx.2,n]

end WallPath.Nonlinear.Audit

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
