/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationMass
public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationWall

/-! # The exact transported-cell calibration and the physical quadratic discrepancy -/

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

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

variable {D W : Set Space} {A B V X : Space → Space} {Φ : Space ≃ₜ Space}
    {η h γ p : ℝ} {n : Space → ℝ}

/-- The discrepancy uses the same fixed extension on every image of the
given cell, including the portion swept across the old interface. -/
def remainder (D : Set Space) (Φ : Space ≃ₜ Space) (B A X : Space → Space) :=
  Load.energy (Φ '' D) (pushField Φ (B + X) - A)

def pressure (A : Space → Space) (p : ℝ) (y : Space) := ‖A y‖^2 + 2*p

def difference (D : Set Space) (Φ : Space ≃ₜ Space) (A : Space → Space) (p : ℝ) :=
  (∫ y in Φ '' D, pressure A p y) - ∫ x in D, pressure A p x

theorem square_identity {Y : Space → Space}
    (s : MemLp Y 2 (volume.restrict D)) (t : MemLp A 2 (volume.restrict D)) :
    Load.energy D (Y-A) = Load.energy D Y + Load.energy D A - 2 * (∫ y in D, ⟪Y y,A y⟫) := by
  simp only [Load.energy,Pi.sub_apply,norm_sub_sq_real]
  erw [integral_add ((square_int s).sub ((pair_int s t).const_mul 2)) (square_int t),
    integral_sub (square_int s) ((pair_int s t).const_mul 2),integral_const_mul]
  ring

theorem Extension.mem (a : Extension D B A) (s : Side D B) (Φ : Space ≃ₜ Space) :
    MemLp A 2 (volume.restrict (Φ '' D)) :=
  (shell_mem (s.cp.image Φ.continuous) a.smooth.continuous.continuousOn).mono_measure
    (Measure.restrict_mono (image_mono subset_closure) le_rfl)

theorem pressure_int (cp : IsCompact (closure D)) (c : Continuous A) (p : ℝ) :
    (∫ y in D, pressure A p y) = Load.energy D A + 2*p * volume.real D := by
  have i : IntegrableOn (fun y => ‖A y‖^2) D :=
    (((c.norm.pow 2).continuousOn).integrableOn_compact cp).mono_set subset_closure
  have k : IntegrableOn (fun _ : Space => 2*p) D :=
    integrableOn_const (measure_ne_top_of_subset subset_closure cp.measure_lt_top.ne)
  rw [show pressure A p = (fun y => ‖A y‖^2 + 2*p) from rfl,integral_add i k,setIntegral_const,
    smul_eq_mul,mul_comm (volume.real D)]
  rfl

theorem Extension.cell (a : Extension D B A) (s : Side D B) (no : Local D W B) :
    ∃ η : ℝ, 0 < η ∧ ∀ {V : Space → Space} {Φ : Space ≃ₜ Space} {h : ℝ},
      Chart W V Φ → ContDiff ℝ 2 V → tsupport V ⊆ W → Size V h → h ≤ η →
      ∀ {X : Space → Space} {n : Space → ℝ} {γ : ℝ}, NullFlux D X → Mass D γ n → 1 < γ →
      ∀ p : ℝ, excess D V B X n p γ =
        remainder D Φ B A X + (∫ x in D, compression V n p γ x) - difference D Φ A p := by
  obtain ⟨r,pr,t⟩ := a.threshold s.cp
  refine ⟨r,pr,?_⟩
  intro V Φ h w cv sv z d X n γ u m pg p
  obtain ⟨j,k⟩ := t z d
  have e : Load.energy D A = Load.energy D B := by
    apply setIntegral_congr_fun s.md
    intro x hx
    simp [a.same (subset_closure hx)]
  have cp : IsCompact (closure (Φ '' D)) := by
    rw [← Φ.image_closure]
    exact s.cp.image Φ.continuous
  rw [change w cv z s u m pg,remainder,square_identity (push_square w s u) (a.mem s Φ),
    fixedpair s no w cv sv a j (k w) u,difference,pressure_int cp a.smooth.continuous,
    pressure_int s.cp a.smooth.continuous,e]
  ring

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
