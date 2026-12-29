/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditMass

/-! # Eulerian energy for general plasma trials -/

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

variable {B V X Y Z : Space → Space} {Φ χ : Space ≃ₜ Space} {D W K : Set Space}
variable {γ : ℝ} {n m : Space → ℝ}

/-- Pointwise cancellation of the Jacobian in the magnetic and pressure terms.
The pressure argument includes the constant vacuum permeability. -/
theorem energy_law (w : Chart W V Φ) (B X : Space → Space) (n : Space → ℝ)
    (p γ : ℝ) (x : Space) :
    pathJac V 1 x * (‖pushField Φ (B+X) (Φ x)‖^2 +
      (2*p/(γ-1)) * (pushMass Φ n (Φ x))^γ) = stored V B X n p γ x := by
  have nz : ∀ y ∈ (Set.univ : Set Space), (fderiv ℝ Φ y).det ≠ 0 :=
    fun y _ => by rw [w.jac]; exact (w.pos y).ne'
  have e := push_law (B+X) nz x (mem_univ _)
  rw [w.jac,abs_of_pos (w.pos x),w.apply_deriv,Pi.add_apply] at e
  simp only [stored,pushMass_apply w]
  rw [← e,norm_smul,Real.norm_eq_abs,abs_of_pos (w.pos x),mul_pow]
  have z := (w.pos x).ne'
  field_simp

/-- General physical plasma energy is independent of coordinates. -/
theorem energy_formula {a : ℝ} (s : Side D B) (w : Chart W V Φ) (c : ContDiff ℝ 2 V)
    (sz : Size V a) (e : Preserved D X) (m : Mass D γ n) (p : ℝ) :
    excess D V B X n p γ =
      (∫ y in Φ '' D, ‖pushField Φ (B+X) y‖^2 + (2*p/(γ-1)) * (pushMass Φ n y)^γ) -
        (∫ x in D, initial B p γ x) := by
  have h := moved_integral w s.md (stored_int s m c sz e.null (fun _ _ => w.pos _) p)
    (b := fun y => ‖pushField Φ (B+X) y‖^2 + (2*p/(γ-1)) * (pushMass Φ n y)^γ)
    (ae_of_all _ (energy_law w B X n p γ))
  rw [excess,h.2]

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
