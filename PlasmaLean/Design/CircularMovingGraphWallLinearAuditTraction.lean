/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditFaces

/-! # Distributional tractions for every finite-energy trajectory -/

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

namespace Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

@[simp] theorem magnetic_zero {D : Set Space} (B : Space → Space)
    (Q : ShellL2 D) (μ : ℝ) : magnetic D B Q μ 0 = 0 := by
  have e : frozen 0 B = 0 := by
    have z : (fun y => cross ((0 : Space → Space) y) (B y)) = (fun _ => (0:Space)) := by
      ext y i
      simp [cross]
    rw [frozen,z]
    ext y i
    fin_cases i <;> simp [fieldCurl,curlOp]
  simp [magnetic,e]

@[simp] theorem plasma_zero {D : Set Space} (B : Space → Space)
    (Q : ShellL2 D) (d : L2box D ℝ) (w : ShellL2 D) (μ γ p ρ : ℝ) :
    plasma D B Q d w μ γ p ρ 0 = 0 := by
  simp [plasma,fieldDiv,divOp]

variable (e : Strain u s) (k : Labels u s)

theorem tractions_iff (hr : 0 < ρ) (hs : 0 < σ) (x : s.V) (w : Dilation.KineticSpace v) :
    Tractions i o Ψ W (residual u s e k x w) ↔ Represents s.j x w :=
  ⟨fun h => (balance_iff u s e k hr hs x w).mp h.balance,
    fun h => Balanced.faces u ((balance_iff u s e k hr hs x w).mpr h)⟩

/-- Vanishing of all purely tangential work. This includes the interior
equations by taking tests supported off the faces. -/
theorem tangential {x : s.V} {w : Dilation.KineticSpace v}
    (h : Tractions i o Ψ W (residual u s e k x w)) :
    let r := residual u s e k x w
    (∀ I, ContDiff ℝ 1 I → component Ψ i I = 0 → r.inner I = 0) ∧
    (∀ J, ContDiff ℝ 1 J → component Ψ i J = 0 → component Ψ o J = 0 → r.middle J = 0) ∧
    (∀ Z, ContDiff ℝ 1 Z → tsupport Z ⊆ W → component Ψ o Z = 0 → r.gap Z = 0) := by
  obtain ⟨P,Q,R,S,a,b,c,_⟩ := h
  have l := a 0 contDiff_const
  have m := b 0 contDiff_const
  have n := c 0 contDiff_const (by simp)
  simp [residual] at l m n
  refine ⟨fun I d t => ?_,fun J d t r => ?_,fun Z d g t => ?_⟩
  · rw [a I d,t,← l]
  · rw [b J d,t,r]
    exact m.symm
  rw [c Z d g,t,n,neg_zero]

theorem time_tractions (hr : 0 < ρ) (hs : 0 < σ)
    {x : s.V} {w : Dilation.KineticSpace v} {f : ℝ → s.V} {g : ℝ → Dilation.KineticSpace v}
    (r : Global s.j x w f g) {φ : ℝ → ℝ} (c : ContDiff ℝ 2 φ) (h : HasCompactSupport φ) :
    Tractions i o Ψ W (residual u s e k (average φ f) (-s.j (average (deriv (deriv φ)) f))) :=
  (tractions_iff u s e k hr hs _ _).mpr (time_displacement r c h)

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
