/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallJumpFace

/-! # Two-sided pressure cancellation at a closed interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace


namespace WallPath


open Fields.QSRank

private theorem scale_total {l p q μ : ℝ} {a b : Space} (pl : 0 < l)
    (e : ‖b‖^2 - ‖a‖^2 = 2*(μ*(p-q)/l^2)) :
    ⟪l • a,l • a⟫/2 + μ*p = ⟪l • b,l • b⟫/2 + μ*q := by
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,norm_smul,norm_smul,
    mul_pow,mul_pow,Real.norm_eq_abs,sq_abs]
  have eq : l^2*(‖b‖^2-‖a‖^2) = 2*μ*(p-q) := by
    rw [e]
    field_simp
  linarith

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K R : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H V : Space → Space} {f g : Label}
    {v : TraceVacuum l j A B G F}

/-- The first-order interface contributions vanish. The two second-order
ones are precisely the signed pressure-gradient terms in the ideal form. -/
theorem wall_jump (data : WallData v H μ p q b i o U J D R Ψ C)
    (cv : ContDiff ℝ 2 V)
    (fi : ∀ z, ⟪V (movedPoint Ψ i z),movedNormal Ψ i z⟫ = f z)
    (fo : ∀ z, ⟪V (movedPoint Ψ o z),movedNormal Ψ o z⟫ = g z) :
    movedFlux Ψ i (stress V v.G (μ*q)) - movedFlux Ψ i (stress V v.F (μ*p)) = 0 ∧
    movedFlux Ψ o (stress V (H+v.correction.Y) 0) - movedFlux Ψ o (stress V v.G (μ*q)) = 0 ∧
    movedFlux Ψ i (endFlux V v.G (μ*q)) - movedFlux Ψ i (endFlux V v.F (μ*p)) =
      Load.potential (normalJump (torusMap v.R v.z) (movedNormal Ψ i) v.F v.G) f ∧
    movedFlux Ψ o (endFlux V (H+v.correction.Y) 0) - movedFlux Ψ o (endFlux V v.G (μ*q)) =
      Load.potential (normalJump (torusMap v.S v.w) (movedNormal Ψ o) v.G (H+v.correction.Y)) g := by
  obtain ⟨pl,_,⟨Ω,vac,sub,ej⟩,ji,jo⟩ := data.pressure
  obtain ⟨c1,c2,c3,c4⟩ := trace_curls v data.ref.oi data.ref.oo data.ref.nest
    (congrFun data.first) (congrFun data.last) data.inner data.outer vac sub
  have e (z) : (H+v.correction.Y) (torusMap v.S v.w z) = l • F z := by
    have ev (p : ↥K) : jetValue j p = H p := by rw [ej,jetValue_vacuum vac sub]
    have eq := v.trace₄ z
    rw [ev] at eq
    exact eq
  have bi (z) : total v.F (μ*p) (torusMap v.R v.z z) = total v.G (μ*q) (torusMap v.R v.z z) := by
    rw [total,total,v.trace₁,v.trace₂]
    exact scale_total pl (ji z)
  have bo (z) : total v.G (μ*q) (torusMap v.S v.w z) =
      total (H+v.correction.Y) 0 (torusMap v.S v.w z) := by
    rw [total,total,v.trace₃,e]
    simpa only [mul_zero] using scale_total pl (jo z)
  obtain ⟨a,c⟩ := face_jump data.reg data.first v.dom.inner.immersion cv
    v.coreVac.isOpen v.shellVac.isOpen v.coreVac.contDiffOn v.shellVac.contDiffOn
    v.dom.inside c1 c2 (fun z => by rw [v.trace₁]; exact v.tangent₁ z)
    (fun z => by rw [v.trace₂]; exact v.tangent₂ z) bi fi
  have ce : ContDiffOn ℝ 1 (H+v.correction.Y) Ω :=
    (vac.contDiffOn.of_le (by norm_num)).add v.correction.cy.contDiffOn
  obtain ⟨b,d⟩ := face_jump data.reg data.last v.dom.outer.immersion cv
    v.shellVac.isOpen vac.isOpen v.shellVac.contDiffOn ce
    (fun _ h => ⟨(v.dom.outside h).1,sub (v.dom.outside h).2⟩)
    c3 c4 (fun z => by rw [v.trace₃]; exact v.tangent₃ z)
    (fun z => by rw [e]; exact v.tangent₄ z) bo fo
  exact ⟨a,b,c,d⟩

end WallPath

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
