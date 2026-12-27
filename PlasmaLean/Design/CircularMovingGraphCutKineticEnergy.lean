/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutKineticCap

/-! # Relativistic observables for the cube corrections -/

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
namespace Cuts
open Metric
open PhaseMoment

namespace Capped

/-- Units with light speed one. The parameter is rest energy. -/
def shellEnergy (m : ℝ) (p : Space) := √(m^2 + ‖p‖^2)

def speedField (m : ℝ) (p : Space) := (shellEnergy m p)⁻¹ • p

def labWeight (m : ℝ) (p : Space) := shellEnergy m p - m

variable {m : ℝ}

theorem shell_pos (pm : 0 < m) (p : Space) : 0 < shellEnergy m p := by
  unfold shellEnergy
  positivity

theorem shell_smooth (pm : 0 < m) : ContDiff ℝ ∞ (shellEnergy m) := by
  refine (contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt ?_
  intro p
  change m^2 + ‖p‖^2 ≠ 0
  positivity

theorem speed_smooth (pm : 0 < m) : ContDiff ℝ ∞ (speedField m) :=
  ((shell_smooth pm).inv (fun p => (shell_pos pm p).ne')).smul contDiff_id

theorem speed_bound (pm : 0 < m) (p : Space) : ‖speedField m p‖ ≤ 1 := by
  rw [speedField,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (shell_pos pm p).le),
    inv_mul_le_iff₀ (shell_pos pm p),mul_one]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

variable {W : Set Space} (u : Capped W)

/-- The observation uses the scaled first moment √(m/2) V, so the
uncentered second moment is exactly m |V|² / 2. -/
def rawWeight (m : ℝ) (p : Space) := m/2 * ‖u.V p‖^2

def raw (m : ℝ) := u.moment (u.rawWeight m)
def lab (m : ℝ) := u.moment (labWeight m)
def dispersion (m : ℝ) := u.moment (fun p => labWeight m p - u.rawWeight m p)

theorem scaled (pm : 0 < m) (eq : u.V = speedField m) (p : Space) :
    ‖√(m/2) • u.V p‖ ≤ √(m/2) ∧ ‖√(m/2) • u.V p‖^2 = u.rawWeight m p := by
  rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  constructor
  · exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (by rw [eq]; exact speed_bound pm _)
  · rw [mul_pow,Real.sq_sqrt (by positivity)]
    rfl

theorem physical (pm : 0 < m) (eq : u.V = speedField m) :
    Cube.Moments W √(m/2) u.number (u.current √(m/2)) :=
  u.moments (ae_of_all _ fun p => (u.scaled pm eq p).1)

theorem raw_smooth (m : ℝ) : ContDiff ℝ ∞ (u.rawWeight m) :=
  contDiff_const.mul (u.velocity.norm_sq ℝ)

theorem lab_smooth (pm : 0 < m) : ContDiff ℝ ∞ (labWeight m) :=
  (shell_smooth pm).sub contDiff_const

theorem energy (pm : 0 < m) :
    Cube.Weak W (u.lab m) ∧ Cube.Weak W (u.raw m) ∧ Cube.Weak W (u.dispersion m) :=
  ⟨u.weak (lab_smooth pm),u.weak (u.raw_smooth m),
    u.weak ((lab_smooth pm).sub (u.raw_smooth m))⟩

theorem lab_sub (pm : 0 < m) (t : ℝ) (x : Space) :
    u.lab m t x - u.dispersion m t x = u.raw m t x := by
  rw [sub_eq_iff_eq_add',dispersion,lab,raw,moment,moment,moment,PhaseMoment.mean,
    PhaseMoment.mean,PhaseMoment.mean,← integral_add
      ((u.parts ((lab_smooth pm).sub (u.raw_smooth m))).slice t x)
      ((u.parts (u.raw_smooth m)).slice t x)]
  exact integral_congr_ae (ae_of_all _ (fun p => by simp [part]; ring))

end Capped
end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
