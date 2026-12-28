/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteDefect

/-! # A single physical field estimate on all three moving regions -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {γ h L : ℝ}

variable {T S Φ : Space ≃ₜ Space}

open FiniteLift

/-- Sum of the three squared field errors, using the side of origin
to define the one-sided reference value at a moved face. -/
def fieldError (v : TraceVacuum l j A M G F) (W : Set Space) (Φ : Space ≃ₜ Space)
    (V H X Y Z : Space → Space) :=
  defect (core v.R v.z) Φ V v.F X +
  defect (core v.S v.w \ core v.R v.z) Φ V v.G Y +
  defect (W \ core v.S v.w) Φ V (H+v.correction.Y) Z

def Trial.moved (r : Trial v W γ) (Φ : Space ≃ₜ Space) (H V : Space → Space) :=
  fieldError v W Φ V H (pushField Φ (v.F+r.X)) (pushField Φ (v.G+r.Y))
    (pushField Φ (H+v.correction.Y+r.Z))

include u

theorem Trial.moved_le (r : Trial v W γ) (w : Motion i o Ψ W f g V Φ)
    (z : Size V h) (c : Compatible v H W μ p q L)
    (l : h ≤ 1) (tiny : 2*(2+L)*h ≤ 1/4) :
    r.moved Φ H V ≤ 16*r.field H V + weight v W * (cubic L*h^3) := by
  have x := defect_bound (inner_side v) w.map w.smooth z c.1 l tiny c.2.1 r.inner.null
  have y := defect_bound (middle_side u) w.map w.smooth z c.1 l tiny c.2.2.1 r.middle.null
  have a := defect_bound (outer_side u) w.map w.smooth z c.1 l tiny c.2.2.2 r.outer
  unfold Trial.moved fieldError Trial.field magnetic weight
  linarith only [x,y,a]

theorem Trial.moved_energy (r : Trial v W γ) (w : Motion i o Ψ W f g V Φ)
    (z : Size V h) (c : Compatible v H W μ p q L)
    (l : h ≤ 1) (tiny : 2*(2+L)*h ≤ 1/4)
    (pay : weight v W * (cubic L*h^3) ≤ (weightedRow i f f + weightedRow o g g)/2)
    (pg : 1 < γ) :
    r.moved Φ H V / 128 + shape i o f g C / 2 + r.internal V μ p q ≤
      r.changeEnergy H V μ p q := by
  have s := r.moved_le u w z c l tiny
  obtain ⟨_,_,a⟩ := r.estimate u w.wall
  have e : (i.loadHalf f + o.loadHalf g)/C ≤ r.field H V :=
    (div_le_iff₀ u.pos).mpr (by rw [mul_comm]; exact a)
  have b := summed u w.wall w.smooth z w.map.pos r pg c l tiny
  have d := add_nonneg (weightedRow_nonneg i f) (weightedRow_nonneg o g)
  unfold shape
  linarith only [b,d,e,s,pay]

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
