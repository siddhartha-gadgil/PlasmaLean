/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditDomain
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressPressures

/-! # Order minus one-half tractions for the finite-energy evolution -/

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

variable (e : Strain u s) (k : Audit.Labels u s)

/-- The L² data on a time-tested solution determine four bounded normal
pressure functionals on the half-order Fourier trace space. -/
theorem pressures (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ)
    (x : s.V) (w : Dilation.KineticSpace v)
    (law : Tractions i o Ψ W (Audit.residual u s e k x w)) :
    Pressures i o Ψ W (Audit.residual u s e k x w) := by
  obtain ⟨r⟩ := normal_exists u s pm pg
  obtain ⟨Q,R,b⟩ := two_faces u s r k pm pp pq pg hr hs (work u s e x w)
    (work_kernel u s e k x w pm pp pq pg hr hs (approximations u).2 law)
  obtain ⟨L,M,jump⟩ := jumps u s r e k x w pm pp pq pg hr hs
  apply reconstruct u (Q := Q) (R := R) (L := L) (M := M) _ law.balance
    (by simp [Audit.residual])
  intro Y c
  let a := joined i o Ψ c
  have p := reads u s r a
  have q := jump a
  exact ⟨_,_,p.1,p.2,(work_eq u s e k x w hs a).symm.trans (b (s.i a)),q.1.symm,q.2.symm⟩

/-- The distributional-in-time equation supplies the pressures for every
compactly supported twice continuously differentiable temporal test. -/
theorem time_pressures (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ)
    {x : s.V} {w : Dilation.KineticSpace v} {f : ℝ → s.V} {g : ℝ → Dilation.KineticSpace v}
    (r : Global s.j x w f g) {φ : ℝ → ℝ} (c : ContDiff ℝ 2 φ) (h : HasCompactSupport φ) :
    Pressures i o Ψ W (Audit.residual u s e k (average φ f) (-s.j (average (deriv (deriv φ)) f))) :=
  pressures u s e k pm pp pq pg hr hs _ _ (time_tractions u s e k hr hs r c h)

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
