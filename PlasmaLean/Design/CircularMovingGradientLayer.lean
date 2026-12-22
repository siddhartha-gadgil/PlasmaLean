/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingEnclosingFace
public import PlasmaLean.Design.CircularMovingDoubleExtension
public import PlasmaLean.Design.CircularStackDoubleField

/-! # Representing a harmonic gradient by dipoles on an enclosing torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

variable (i : CurvedFace)

open CoilControl
open scoped RealInnerProductSpace

open PhaseData

open SmoothBoundary

theorem gradient_layer (o : CurvedFace) (out : o.Outward (core o.R o.z))
    (cp : IsCompact (closure (core o.R o.z))) (solve : NeumannSolvable o)
    {Ω : Set Space} {B : Space → Space} {h : Space → ℝ}
    (sub : closure (core o.R o.z) ⊆ Ω) (vac : VacuumField Ω B)
    (dh : ∀ x ∈ Ω, HasFDerivAt h (innerSL ℝ (B x)) x)
    {K : Set Space} (inc : K ⊆ core o.R o.z) {μ : ℝ} (pm : 0 < μ) :
    ∃ (F : ↥angularCell → Frame K) (c : ↥angularCell → ℝ),
      Continuous (fun q => (F q).centre) ∧ Continuous (fun q => (F q).u) ∧
      Continuous (fun q => (F q).v) ∧ Continuous c ∧
      EqOn B (fun y => ∫ q, c q • dipole μ (F q).centre (F q).u (F q).v y ∂squareMeasure)
        (core o.R o.z) := by
  obtain ⟨a,eq,cf⟩ := o.double_extension cp sub vac dh
  obtain ⟨b,mb,matchN⟩ := solve _ cf (flux_periodic o a.Y)
  have ne : (core o.R o.z).Nonempty := by
    obtain ⟨r,pr,go⟩ := out
    exact ⟨_,(go _ ⟨half_pos pr,half_lt_self pr⟩ 0).1⟩
  have axis : circle 0 ∈ core o.R o.z :=
    mem_pathComponentIn_self (pathComponentIn_nonempty_iff.mp ne)
  have rep := Newtonian.double_potential o out axis cp a b mb matchN
  have grad (x) (hx : x ∈ core o.R o.z) : HasFDerivAt a.u (innerSL ℝ (a.Y x)) x := by
    have e : fderiv ℝ a.u x = innerSL ℝ (a.Y x) := ContinuousLinearMap.ext (a.grad x hx)
    rw [← e]
    exact (a.cu.differentiable one_ne_zero x).hasFDerivAt
  obtain ⟨F,c,cc,cu,cv,ca,lay⟩ := double_layer o inc
    ((b.cu.continuous.sub a.cu.continuous).comp o.ak.continuous) grad rep pm
  exact ⟨F,c,cc,cu,cv,ca,(eq.mono subset_closure).symm.trans lay⟩

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
