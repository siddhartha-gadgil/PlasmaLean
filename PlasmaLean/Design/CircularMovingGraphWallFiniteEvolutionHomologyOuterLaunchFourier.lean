/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFourierMollify

/-! # Representation of a smooth angular orbit by a periodic pressure density -/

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

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip




open FourierTest

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : (Plane → ℝ) → E} {L : (Plane → ℝ) → ℝ}

/-- A regular angular orbit has a C⁵ density with respect to the physical
angular coordinate measure. No linearity of the auxiliary map is needed. -/
theorem representation_five (a : SmoothOrbit M L) :
    ∃ f : Plane → ℝ, ContDiff ℝ 5 f ∧ Periodic f ∧
      ∀ h : Plane → ℝ, ContDiff ℝ 2 h → Periodic h →
        L h = ∫ z, f z * h z ∂cellMeasure := by
  obtain ⟨f,c,p,r⟩ := FourierTest.density a
  refine ⟨f,c,p,fun h ch ph => ?_⟩
  have u : FourierTest.Represents L f h := by
    apply FourierTest.limit a c.continuous ch ph
    intro ε pe
    obtain ⟨g,cg,pg,v⟩ := FourierTest.approximate ch ph ε pe
    exact ⟨g,cg.of_le (by simp),pg,FourierTest.smooth a c.continuous r cg pg,v⟩
  exact Eq.trans u (integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _))

/-- Representation at the regularity of the allowed angular tests. -/
theorem representation (a : SmoothOrbit M L) :
    ∃ f : Plane → ℝ, ContDiff ℝ 2 f ∧ Periodic f ∧
      ∀ h : Plane → ℝ, ContDiff ℝ 2 h → Periodic h →
        L h = ∫ z, f z * h z ∂cellMeasure := by
  obtain ⟨f,c,p,r⟩ := representation_five a
  exact ⟨f,c.of_le (by norm_num),p,r⟩

/-- Continuous periodic representatives are unique even when equality
is known only on the allowed test class. -/
theorem representation_unique {f g : Plane → ℝ}
    (cf : Continuous f) (pf : Periodic f) (cg : Continuous g) (pg : Periodic g)
    (eq : ∀ h : Plane → ℝ, ContDiff ℝ 2 h → Periodic h →
      (∫ z, f z * h z ∂cellMeasure) = ∫ z, g z * h z ∂cellMeasure) : f = g := by
  apply realLoad_unique cf pf cg pg
  funext k
  rw [← probe_pair k cf,← probe_pair k cg]
  simpa only [mul_comm] using eq _ (probe_smooth k) (probe_periodic k)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
