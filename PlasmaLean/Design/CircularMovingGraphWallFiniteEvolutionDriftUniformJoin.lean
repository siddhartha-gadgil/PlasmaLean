/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftUniformFlow
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorFamilyPhysical

/-! # One moving-interface interval for a ball of translation velocities -/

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

namespace Evolution

open Material WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

namespace Drift

open Hyperbolic Interior

variable {φ : Space → ℝ} {T L τ : ℝ}
  {Z : Space → ℝ → Profile MHD.Index} {P : Space → ℝ → Space ≃ₜ Space}

/-- A single family of actual moving solutions with one lifetime, one
separating cutoff, fixed reference densities and explicit launch velocity. -/
structure MovingFamily (v : TraceVacuum l j A M G F) (H : Space → Space) (W : Set Space)
    (μ p q ρ σ γ : ℝ) (φ : Space → ℝ) (L τ : ℝ)
    (Z : Space → ℝ → Profile MHD.Index) (P : Space → ℝ → Space ≃ₜ Space) : Prop where
  positive : 0 < τ
  solve : ∀ c ∈ closedBall (0:Space) L, Solution v H W μ p q ρ σ γ (paths (P c)) (Icc 0 τ)
  launch : ∀ c ∈ closedBall (0:Space) L, Material.velocity (P c) 0 = ramp φ c
  run : ∀ c ∈ closedBall (0:Space) L, Realization φ c (Icc 0 τ) v.G (P c)
      (MHD.N (Z c)) (MHD.U (Z c)) (MHD.G (Z c))

theorem MovingFamily.layer_eq (h : MovingFamily v H W μ p q ρ σ γ φ L τ Z P)
    {c : Space} (a : c ∈ closedBall (0:Space) L) (ht : t ∈ Icc 0 τ) :
    EqOn (MHD.physical v.G (P c) t) (Z c t) (testing φ) := by
  intro x hx
  have r := h.run c a
  have e : spatialVelocity (P c) t x = MHD.U (Z c) t x := by
    have z : x ∈ band φ (1/8) (7/8) :=
      ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    rw [spatialVelocity,Function.comp_apply,r.velocity t ht,Homeomorph.apply_symm_apply,
      joined_eq z]
  rw [MHD.physical,r.density t ht hx,e,r.magnetic t ht hx]
  exact MHD.pack_read _

include u

theorem uniform_join (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ)
    (d : Cut φ (core v.R v.z) (core v.S v.w)) (o : 0 < T)
    {M : ℝ} (m : 0 < M)
    (h : ∀ c ∈ closedBall (0:Space) L,
      Layer φ c (Icc (-T) T) v.G μ q σ γ (MHD.N (Z c)) (MHD.U (Z c)) (MHD.G (Z c)) ∧
      (∀ x ∈ band φ (1/8) (7/8), ‖MHD.U (Z c) 0 x‖ ≤ ‖c‖) ∧
      (∀ x ∈ band φ (1/8) (7/8), MHD.U (Z c) 0 x = Real.smoothTransition (3*φ x-1) • c) ∧
      (∀ t ∈ Icc (-T) T, ∀ x ∈ band φ (1/8) (7/8), ‖MHD.U (Z c) t x‖ ≤ M)) :
    ∃ τ ∈ Ioc 0 (T/2), ∃ P, MovingFamily v H W μ p q ρ σ γ φ L τ Z P := by
  obtain ⟨τ,w,flow⟩ := uniform_flow (B := v.G) (μ := μ) (p := q) (ρ := σ) (γ := γ)
    d o (show 0 < max M L from lt_max_of_lt_left m)
  have r (c : Space) (a : c ∈ closedBall (0:Space) L) :=
    flow (h c a).1 (le_max_of_le_right (by simpa using a : ‖c‖ ≤ L))
      (fun _ ht _ hx => le_max_of_le_left ((h c a).2.2.2 _ ht _ hx))
  choose! P f b using r
  have z := left_mem_Icc.mpr w.1.le
  refine ⟨τ,w,P,w.1,?_,?_,f⟩
  · intro c hc
    have i := f c hc
    exact from_flow u pr ps pg d z i.start (fun t ht => ⟨i.slice t ht,b c hc t ht⟩)
  intro c hc
  funext x
  have i := f c hc
  rw [i.velocity 0 z,i.start,Homeomorph.refl_apply,id_eq,joined_launch (h c hc).2.2.1]
  rfl

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
