/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteGapMinimum
public import PlasmaLean.Design.CircularMovingGraphWallFiniteMaterialWork

/-! # Spatial vacuum work for a static field at one instant -/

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

namespace Gap

open Material WallVacuum

variable {D W : Set Space} {B Y V X Z : Space → Space}
    {R : ℝ → Space ≃ₜ Space} {t s : ℝ} {x : Space} {I : Set ℝ}

variable {a b : Space} {L r m : ℝ}

/-- Closed moments give the fluxes. The variational Maxwell equation
is imposed against every square-integrable zero-flux perturbation. -/
structure Static (D : Set Space) (B : Space → Space) (Φ : Space ≃ₜ Space) (Y : Space → Space) :
    Prop where
  flux : Allowed D Φ B Y
  orth : ∀ X, NullFlux (Φ '' D) X → (∫ y in Φ '' D, ⟪Y y,X y⟫) = 0

theorem Static.least (a : Static D B (R t) Y) (g : Side D B)
    (u : Allowed D (R t) B X) :
    Load.energy (R t '' D) Y ≤ Load.energy (R t '' D) X := by
  have k : Same (R t '' D) Y X :=
    fun F f => (u.2 F f).trans (a.flux.2 F f).symm
  have q := null_difference (moved_compact _ g.cp) a.flux.1 u.1 k
  have r := a.orth _ q
  have h (x : Space) : ‖X x‖^2 =
      ‖Y x‖^2 + 2*⟪Y x,(X-Y) x⟫ + ‖(X-Y) x‖^2 := by
    rw [Pi.sub_apply,inner_sub_right,norm_sub_sq_real,real_inner_self_eq_norm_sq,real_inner_comm]
    ring
  have s := square_int a.flux.1
  have z := (pair_int a.flux.1 q.mem).const_mul 2
  have m : IntegrableOn (fun x => ‖Y x‖^2 + 2*⟪Y x,(X-Y) x⟫) (R t '' D) := s.add z
  unfold Load.energy
  simp_rw [h]
  rw [integral_add m (square_int q.mem),integral_add s z,integral_const_mul,r,
    mul_zero,add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

theorem Static.reference (a : Static D B (R t) Y) (g : Side D B) (w : Chart W V (R t)) :
    ∃ Z, Optimizer D B R t Z ∧ pushField (R t) Z = Y := by
  obtain ⟨Z,n,e⟩ := (allowed_iff g w).mp a.flux
  refine ⟨B+Z,⟨by rwa [add_sub_cancel_left],?_,?_⟩,e⟩
  · intro U u
    rw [← form_integral g.md w,e]
    exact a.orth _ (u.push g.cp g.md w.smooth w.backward)
  · intro X h
    rw [← energy g.md w,← energy g.md w,e]
    exact a.least g ((allowed_iff g w).mpr ⟨X-B,h,by rw [add_sub_cancel]⟩)

theorem Static.rate_spatial {A : ℝ → Space → Space} (a : Static D B (R t) Y) (g : Side D B)
    (w : ∀ s ∈ I, Chart W (A s) (R s))
    (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2)) (ht : t ∈ I) :
    HasDerivWithinAt (fun s => minimum D B (R s))
      (2 * ∫ y in R t '' D, first (spatialVelocity R t) Y 0 y) I t := by
  obtain ⟨Z,z,rfl⟩ := a.reference g (w t ht)
  rw [← vacuum_spatial g.md c (fun x _ => positive (w t ht) x) Z]
  exact minimum_rate g w c ht z

end Gap
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
