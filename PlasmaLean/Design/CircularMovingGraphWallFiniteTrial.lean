/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteTests

/-! # A finite perturbation at fixed mass and flux -/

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

/-- Finite data transported back through a common chart of the two
interfaces. The two mass densities need only be in L¹ and L^γ. All
three flux increments can be arbitrary L² fields in the indicated
constraint spaces. Vacuum energy minimization is unnecessary. -/
structure Trial (v : TraceVacuum l j A M G F) (W : Set Space) (γ : ℝ) where
  X : Space → Space
  Y : Space → Space
  Z : Space → Space
  n : Space → ℝ
  m : Space → ℝ
  inner : Preserved (core v.R v.z) X
  middle : Preserved (core v.S v.w \ core v.R v.z) Y
  outer : NullFlux (W \ core v.S v.w) Z
  coreMass : Mass (core v.R v.z) γ n
  shellMass : Mass (core v.S v.w \ core v.R v.z) γ m

namespace Trial
variable (r : Trial v W γ)

/-- The exact change of potential energy in magnetic units. -/
def changeEnergy (H V : Space → Space) (μ p q : ℝ) :=
  excess (core v.R v.z) V v.F r.X r.n (μ*p) γ +
  excess (core v.S v.w \ core v.R v.z) V v.G r.Y r.m (μ*q) γ +
  excess (W \ core v.S v.w) V (H+v.correction.Y) r.Z (fun _ => 1) 0 γ

/-- Exact relative internal energy in the two plasma regions. -/
def internal (V : Space → Space) (μ p q : ℝ) :=
  (∫ x in core v.R v.z, compression V r.n (μ*p) γ x) +
    ∫ x in core v.S v.w \ core v.R v.z, compression V r.m (μ*q) γ x

def field (H V : Space → Space) := magnetic v W H V r.X r.Y r.Z

theorem internal_nonneg (pg : 1 < γ) (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q)
    (det : ∀ x, 0 < pathJac V 1 x) : 0 ≤ r.internal V μ p q :=
  add_nonneg (compression_pos r.coreMass det pg (mul_nonneg pm pp))
    (compression_pos r.shellMass det pg (mul_nonneg pm pq))

include u

/-- The vacuum flux condition also kills pairing with the original
vacuum field, including its harmonic correction. -/
theorem vacuum :
    (∫ x in W \ core v.S v.w, ⟪r.Z x,(H+v.correction.Y) x⟫) = 0 := by
  obtain ⟨Ω,vac,sub,_⟩ := u.pressure.2.2.1
  have inc : closure (W \ core v.S v.w) ⊆ Ω :=
    (closure_mono sdiff_subset).trans (u.wall.inside.trans (interior_subset.trans sub))
  have s := outer_side u
  exact r.outer.orthogonal s.cp (side_mem s) (WallVacuum.corrected_visible s.cp s.md
    vac inc v.correction (fun _ h => h.2) _)

theorem estimate (d : WallMotion i o Ψ W f g V V V) :
    0 ≤ r.field H V ∧
    r.field H V / 2 + weightedRow i f f + weightedRow o g g ≤ r.field H V +
      Load.potential (normalJump (torusMap v.R v.z) (movedNormal Ψ i) v.F v.G) f +
      Load.potential (normalJump (torusMap v.S v.w) (movedNormal Ψ o) v.G (H+v.correction.Y)) g ∧
    i.loadHalf f + o.loadHalf g ≤ C * r.field H V := by
  have t := tests u d r.inner.null r.middle.null r.outer
  obtain ⟨a,b,c,e⟩ := d.labels u.reg
  exact ⟨t.nonneg,u.lower f g _ a b c e t⟩

end Trial

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
