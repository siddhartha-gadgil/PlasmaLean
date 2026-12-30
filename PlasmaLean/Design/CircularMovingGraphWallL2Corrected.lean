/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Nearby
public import PlasmaLean.Design.CircularMovingGraphAuditActual

/-! # L² fluxes on the actual corrected configuration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {l μ p q b C : ℝ}
    {U V D K W : Set Space} {j : Jet K 0} {A B G F : Map3}
    {v : TraceVacuum l j A B G F} {H : Space → Space} {f g : Label}
    {L M T : Space → Space}

/-- The all-height wall estimate on a corrected configuration in the
coordinates of its prescribed reference stack. -/
theorem actual_tests (u : WallData v H μ p q b i o U V D W Ψ C)
    (h : WallLowerL2 v H i o Ψ W C) : AtTests i o Ψ v.F v.G (H + v.correction.Y) W C := by
  unfold AtTests Gap normalCost
  rw [u.first,u.last,u.inner,u.outer]
  exact fun {a b e} => h a b e

/-- Three L² volume variations satisfying exactly the outward closed-test
moments of two physical L² heights enjoy the same two quantitative estimates. -/
theorem corrected (u : WallData v H μ p q b i o U V D W Ψ C)
    (h : WallLowerL2 v H i o Ψ W C)
    (hf : SurfaceL2 (torusMap v.R v.z) f) (hg : SurfaceL2 (torusMap v.S v.w) g)
    (load : Flux (torusMap v.R v.z) (torusMap v.S v.w) v.F v.G (H + v.correction.Y)
      (core v.R v.z) (core v.S v.w) W f g L M T) :
    let E := magnetic (core v.R v.z) (core v.S v.w) W L M T
    E/2 + weightedRow i f f + weightedRow o g g ≤ E +
      Load.potential (normalJump (torusMap v.R v.z) (movedNormal Ψ i) v.F v.G) f +
      Load.potential (normalJump (torusMap v.S v.w) (movedNormal Ψ o) v.G (H+v.correction.Y)) g ∧
    i.loadHalf f + o.loadHalf g ≤ C*E ∧ Half i f ∧ Half o g := by
  have estimates : AtFlux i o Ψ v.F v.G (H+v.correction.Y) W C :=
    AtTests.flux (actual_tests u h) u.ref u.wall (u.reg.smooth.of_le (by norm_num)) u.reg.invert
  unfold AtFlux Gap normalCost at estimates
  rw [u.first,u.last,u.inner,u.outer] at estimates
  exact estimates hf hg load

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
