/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionRestVacuum
public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditZero

/-! # The identity map leaves the corrected vacuum field at its unique minimum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Audit
open FiniteLift WallVacuum

variable {D : Set Space} {Φ : Space ≃ₜ Space} {B Y X : Space → Space}

/-- The physical field solving Maxwell's variational equation gives the exact
Pythagorean remainder in the moved gap. -/
theorem static_identity (a : Gap.Static D B Φ Y) (g : Side D B) (u : Allowed D Φ B X) :
    Load.energy (Φ '' D) X = Load.energy (Φ '' D) Y + Load.energy (Φ '' D) (X-Y) ∧
    (Load.energy (Φ '' D) X = Load.energy (Φ '' D) Y ↔ X =ᵐ[volume.restrict (Φ '' D)] Y) := by
  have k : Same (Φ '' D) Y X :=
    fun F f => (u.2 F f).trans (a.flux.2 F f).symm
  have q := null_difference (moved_compact _ g.cp) a.flux.1 u.1 k
  have r := a.orth _ q
  have h (x : Space) : ‖X x‖^2 =
      ‖Y x‖^2 + 2*⟪Y x,(X-Y) x⟫ + ‖(X-Y) x‖^2 := by
    rw [Pi.sub_apply,inner_sub_right,norm_sub_sq_real,real_inner_self_eq_norm_sq,real_inner_comm]
    ring
  have s := square_int a.flux.1
  have z := (pair_int a.flux.1 q.mem).const_mul 2
  have m : IntegrableOn (fun x => ‖Y x‖^2 + 2*⟪Y x,(X-Y) x⟫) (Φ '' D) := s.add z
  have e : Load.energy (Φ '' D) X = Load.energy (Φ '' D) Y + Load.energy (Φ '' D) (X-Y) := by
    unfold Load.energy
    simp_rw [h]
    rw [integral_add m (square_int q.mem),integral_add s z,integral_const_mul,r,
      mul_zero,add_zero]
  refine ⟨e,?_,?_⟩
  · intro i
    have f := energy_zero q.mem (by linarith)
    filter_upwards [f] with x hx
    exact sub_eq_zero.mp hx
  · intro i
    exact integral_congr_ae (i.mono fun _ j => by simp only [j])


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space} {v : TraceVacuum l j A M G F}

/-- With the identity chart, the least field is exactly the corrected field B₂
as an L² class. This includes attainment and the full squared distance formula. -/
theorem vacuum_identity (u : WallData v H μ p q b i o U J D W Ψ C) :
    let Ω := W \ core v.S v.w
    let B₂ := H+v.correction.Y
    Allowed Ω (Homeomorph.refl _) B₂ B₂ ∧
    ∀ X, Allowed Ω (Homeomorph.refl _) B₂ X →
      Load.energy Ω X = Load.energy Ω B₂ + Load.energy Ω (X-B₂) ∧
      (Load.energy Ω X = Load.energy Ω B₂ ↔ X =ᵐ[volume.restrict Ω] B₂) := by
  refine ⟨(Evolution.Rest.vacuum u).flux,?_⟩
  intro X h
  simpa only [Homeomorph.refl_apply,image_id] using
    static_identity (Evolution.Rest.vacuum u) (outer_side u) h

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
