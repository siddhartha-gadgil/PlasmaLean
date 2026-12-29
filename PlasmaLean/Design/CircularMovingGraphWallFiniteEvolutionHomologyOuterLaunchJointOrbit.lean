/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFourier

/-! # Pressure functionals along paths -/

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
  {M : (Plane → ℝ) → E} {L : ℝ → (Plane → ℝ) → ℝ} {t : ℝ}



/-- A first-order distribution on single-valued angular labels. -/
structure OrderOne (l : (Plane → ℝ) → ℝ) : Prop where
  add : ∀ f g : Plane → ℝ, ContDiff ℝ 2 f → Periodic f →
    ContDiff ℝ 2 g → Periodic g → l (f+g) = l f + l g
  smul : ∀ (r : ℝ) (f : Plane → ℝ), ContDiff ℝ 2 f → Periodic f → l (r • f) = r * l f
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ h : Plane → ℝ, ContDiff ℝ 2 h → Periodic h →
    ∀ R : ℝ, 0 ≤ R → (∀ z, ‖h z‖ ≤ R ∧ ‖fderiv ℝ h z‖ ≤ R) → ‖l h‖ ≤ B * R

/-- There need not be a common time interval for all translation directions.
The two angular coordinate directions suffice. -/
structure JointOrbit (M : (Plane → ℝ) → E) (L : ℝ → (Plane → ℝ) → ℝ) : Prop where
  linear : ∀ᶠ t in 𝓝 (0:ℝ), OrderOne (L t)
  bound : ∃ C > (0:ℝ), ∀ h : Plane → ℝ, ContDiff ℝ 2 h → Periodic h →
    ∀ R : ℝ, 0 ≤ R → (∀ z, ‖h z‖ ≤ R ∧ ‖fderiv ℝ h z‖ ≤ R) → ‖M h‖ ≤ C * R
  orbit : ∀ e : Plane, ∃ A : Plane → E →L[ℝ] ℝ, ContDiffAt ℝ 13 A 0 ∧
    ∀ᶠ p in 𝓝 (0:Plane), ∀ h : Plane → ℝ, ContDiff ℝ 2 h → Periodic h →
      L p.1 (fun z => h (z + p.2 • e)) = A p (M h)

namespace OrderOne
variable {l : (Plane → ℝ) → ℝ}

theorem translate (a : OrderOne l) (k : FaceMode) (e : Plane) (t : ℝ) :
    l (fun z => probe k (z+t • e)) =
      l (probe k) * cos (angularRate k e * t) -
      l (probe (-k)) * sin (angularRate k e * t) := by
  let u := cos (angularRate k e * t)
  let v := -sin (angularRate k e * t)
  have h : (fun z => probe k (z+t • e)) = u • probe k + v • probe (-k) := by
    funext z
    simpa only [probe,u,v,Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_mul,sub_eq_add_neg]
      using signed_translate k z e t
  rw [h,a.add (u • probe k) (v • probe (-k)) (by exact contDiff_const.smul (probe_smooth k))
    (per_smul (probe_periodic _) _) (by exact contDiff_const.smul (probe_smooth (-k)))
    (per_smul (probe_periodic _) _),
    a.smul _ _ (probe_smooth _) (probe_periodic _),
    a.smul _ _ (probe_smooth _) (probe_periodic _)]
  unfold u v
  ring


end OrderOne

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
