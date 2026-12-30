/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressFlux
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressVacuum

/-! # Incidence and tangency for the four sides of the pressure interfaces -/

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
namespace WallLinear
open WallClose

namespace Stress
open Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

include u in
theorem faces :
    (range (movedPoint Ψ i) ⊆ closure (Core v)) ∧
    (range (movedPoint Ψ i) ⊆ closure (Middle v)) ∧
    (range (movedPoint Ψ o) ⊆ closure (Middle v)) ∧
    (range (movedPoint Ψ o) ⊆ closure (Exterior v W)) := by
  have e (a : CurvedFace) (d : a.Outward (core a.R a.z)) {P : Set Space}
      (l : Ψ '' core a.R a.z = P) : range (movedPoint Ψ a) ⊆ closure P \ P := by
    rintro _ ⟨x,rfl⟩
    rw [← l,← Ψ.image_closure,← image_sdiff Ψ.injective,a.closure_core_eq d]
    exact ⟨_,⟨Or.inr (mem_range_self x),disjoint_left.mp a.core_off.symm (mem_range_self x)⟩,rfl⟩
  have x := e i u.ref.oi u.inner
  have y := e o u.ref.oo u.outer
  have h : closure (core v.S v.w) \ core v.R v.z ⊆ closure (Middle v) := by
    unfold Middle
    have w : closure (core v.S v.w \ closure (core v.R v.z)) =
        closure (core v.S v.w) \ core v.R v.z := by
      rw [← u.inner,← u.outer,← Ψ.image_closure,← Ψ.image_closure,← image_sdiff Ψ.injective,
        ← image_sdiff Ψ.injective,← Ψ.image_closure]
      exact congrArg (fun s => Ψ '' s) (i.closure_annulus o u.ref.oi u.ref.nest)
    rw [← w]
    exact closure_mono (sdiff_subset_sdiff_right subset_closure)
  exact ⟨fun _ z => (x z).1,
    fun _ z => h ⟨subset_closure (v.nested (x z).1),(x z).2⟩,
    fun _ z => h ⟨(y z).1,fun z' => (y z).2 (v.dom.nested z')⟩,
    fun _ z => subset_closure ⟨u.gap (y z).1,(y z).2⟩⟩

include u in
theorem tangents :
    tangentFace Ψ i v.F ∧ tangentFace Ψ i v.G ∧ tangentFace Ψ o v.G ∧
    tangentFace Ψ o (H + v.correction.Y) := by
  obtain ⟨Ω,vac,sub,eq⟩ := u.pressure.2.2.1
  refine ⟨fun z => ?_,fun z => ?_,fun z => ?_,fun z => ?_⟩
  · rw [u.first,v.trace₁]
    exact u.reg.tangent_perp i (K := torusMap v.R v.z) (congrFun u.first) z (v.tangent₁ z)
  · rw [u.first,v.trace₂]
    exact u.reg.tangent_perp i (K := torusMap v.R v.z) (congrFun u.first) z (v.tangent₂ z)
  · rw [u.last,v.trace₃]
    exact u.reg.tangent_perp o (K := torusMap v.S v.w) (congrFun u.last) z (v.tangent₃ z)
  rw [u.last,Pi.add_apply]
  have h := v.trace₄ z
  have e (x : K) : jetValue j x = H x := by rw [eq,jetValue_vacuum vac sub]
  rw [e] at h
  erw [h]
  exact u.reg.tangent_perp o (K := torusMap v.S v.w) (congrFun u.last) z (v.tangent₄ z)

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
