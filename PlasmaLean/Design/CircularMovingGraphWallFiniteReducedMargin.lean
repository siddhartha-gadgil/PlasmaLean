/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReducedResponse

/-! # Magnetic margin for both moving interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Reduced

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {γ h L : ℝ}

include u

/-- Nonlinear energy controls the magnetic variation, the exact thermal
term and the reference heights, up to a single cubic remainder. -/
theorem combined (d : WallMotion i o Ψ W f g V V V)
    (cv : ContDiff ℝ 2 V) (a : Size V h) (j : ∀ x, 0 < pathJac V 1 x)
    (r : Trial v W γ) (pg : 1 < γ)
    (c : Compatible v H W μ p q L) (l : h ≤ 1) (tiny : 2*(2+L)*h ≤ 1/8) :
    3/8 * r.field H V + (weightedRow i f f + weightedRow o g g) + r.internal V μ p q -
      weight v W * (cubic L * h^3) ≤ r.changeEnergy H V μ p q := by
  have s := inner_side v
  have t := middle_side u
  have w := outer_side u
  have x := integrated s r.coreMass r.inner.null (r.inner.work s) cv a j c.1 l tiny c.2.1 pg
  have y := integrated t r.shellMass r.middle.null (r.middle.work t) cv a j c.1 l tiny c.2.2.1 pg
  have z := integrated w (unit_mass w γ) r.outer (r.vacuum u) cv a j c.1 l tiny c.2.2.2 pg
  have e := (r.estimate u d).2.1
  obtain ⟨s₁,s₂⟩ := surface_variations u cv d.supp d.first d.last
  have p := compression_pos (unit_mass w γ) j pg (le_refl 0)
  unfold Trial.field magnetic at e
  unfold Trial.field magnetic Trial.internal Trial.changeEnergy weight
  linarith only [x,y,z,p,s₁,s₂,e]

end Reduced
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
