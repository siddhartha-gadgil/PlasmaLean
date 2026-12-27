/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphStiffness
public import PlasmaLean.Design.CircularMovingGraphGalerkinAcceleration
public import PlasmaLean.Design.CircularMovingGraphGalerkinConservation

/-! # Global Galerkin evolutions of the realized ideal energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric


open Frequency



open Stress Fields.CylAlgebra

open TraceProduct



open Fields.QSRank


namespace Dilation
variable {L : ℝ}


variable {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E : Map3} {l : ℝ}
  (v : TraceVacuum l j A B D E) (H : Space → Space) (N M : Map3) (μ γ p q : ℝ)



variable (hc : ContinuousOn H K) {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]


def Evolves (L : ℝ) (P : X →ₗ[ℝ] motions v H N M hc) : Prop :=
  let J := (kineticMap v H N M hc L).comp P
  ∃ B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ, (∀ x y, B x y = B y x) ∧
    (∀ x, B x x = work v H N M μ γ p q L (P x).val) ∧
    ∀ x y : X, ∃ u w a : ℝ → X, u 0 = x ∧ w 0 = y ∧
      (∀ t, HasDerivAt u (w t) t) ∧ (∀ t, HasDerivAt w (a t) t) ∧
      (∀ t z, ⟪J (a t), J z⟫ = - B (u t) z) ∧
      ∀ T : ℝ, History v H N M μ γ p q L T (‖J y‖^2 + B x x)
        (fun t => (P (u t)).val) (fun t => ‖J (w t)‖^2)

theorem evolves (pl : 0 < L) (P : X →ₗ[ℝ] motions v H N M hc)
    (inj : Function.Injective ((kineticMap v H N M hc L).comp P))
    (ci : Continuous (normalJump (Forms.torusMap v.R v.z) N v.F v.G))
    (co : Continuous (normalJump (Forms.torusMap v.S v.w) M v.G (H+v.correction.Y))) :
    Evolves v H N M μ γ p q hc L P := by
  unfold Evolves
  intro J
  obtain ⟨B,sym,eq⟩ := stiffness v H N M μ γ p q hc pl P ci co
  refine ⟨B,sym,eq,?_⟩
  intro x y
  obtain ⟨u,w,a,hx,hy,du,dw,weak⟩ := variational_flow J inj B x y
  refine ⟨u,w,a,hx,hy,du,dw,weak,?_⟩
  intro T
  have m (s : ℝ) : inertia v L (P (u s)).val = ‖J (u s)‖^2 :=
    (kineticMap_norm v H N M hc pl _).symm
  refine ⟨fun t _ => (P (u t)).property, fun t _ => sq_nonneg _, ?_, ?_, ?_, ?_⟩
  · intro t _
    rw [← eq,galerkin_conservation J B sym du dw weak t,hx,hy]
  · simp_rw [m]
    exact (show Continuous (fun s => ‖J (u s)‖^2) from
      continuous_iff_continuousAt.mpr fun t => (galerkin_mass J du t).continuousAt).continuousOn
  · intro t _
    simp_rw [m]
    exact (galerkin_mass J du t).differentiableAt
  · intro t _
    simp_rw [m]
    exact galerkin_mass_bound J du t

end Dilation
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
