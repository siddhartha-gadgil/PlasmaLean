/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutKineticGrid
public import PlasmaLean.Design.CircularMovingGraphRelDevice
public import PlasmaLean.Design.CircularMovingGraphAngleTest

/-! # Momentum equations with SI transport, kinetic and velocity observations -/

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

open Metric PhaseMoment Bath.Burn.Retain
open Bath.Burn Bath.Burn.Rel
namespace SI

/-- Thermal slots are deuterium, tritium, electron and slow helium. -/
def coefficient : Fin 4 → ℝ := ![Bosch.D,Bosch.Tm,Bosch.electron,Bosch.A]
def light : ℝ := 299792458
def rest (i : Fin 4) := restEnergy (coefficient i)
def mass (i : Fin 4) := 2*Fusion.keV*coefficient i
def scale (i : Fin 4) := √(mass i/2)
def speed (i : Fin 4) (p : Space) := light • Capped.speedField (rest i) p
def kinetic (i : Fin 4) (p : Space) := Fusion.keV*Capped.labWeight (rest i) p

theorem coefficient_pos (i : Fin 4) : 0 < coefficient i := by
  fin_cases i <;> norm_num [coefficient,Bosch.D,Bosch.Tm,Bosch.electron,Bosch.A]

theorem rest_pos (i : Fin 4) : 0 < rest i := by
  have h := coefficient_pos i
  unfold rest restEnergy
  positivity

theorem mass_pos (i : Fin 4) : 0 < mass i := by
  have h := coefficient_pos i
  unfold mass Fusion.keV
  positivity

theorem scale_eq (i : PulseSpecies) : scale (position i) = velocityScale i := by
  unfold scale mass
  rw [show 2*Fusion.keV*coefficient (position i)/2 = Fusion.keV*coefficient (position i) by ring]
  cases i <;> rfl

theorem speed_le (i : Fin 4) (p : Space) : ‖speed i p‖ ≤ light := by
  rw [speed,norm_smul,Real.norm_of_nonneg (by norm_num [light] : 0 ≤ light)]
  exact mul_le_of_le_one_right (by norm_num [light]) (Capped.speed_bound (rest_pos i) _)

theorem smooth (i : Fin 4) : ContDiff ℝ ∞ (kinetic i) :=
  contDiff_const.mul (Capped.lab_smooth (rest_pos _))

theorem speed_smooth (i : Fin 4) : ContDiff ℝ ∞ (speed i) :=
  (contDiff_const (c := light)).smul (Capped.speed_smooth (rest_pos i))

/-- The SI raw second moment equals the velocity diagnostic in joules. -/
theorem raw_si (i : Fin 4) (p : Space) :
    mass i / 2 * ‖speed i p‖^2 =
      Fusion.keV*(rest i*‖Capped.speedField (rest i) p‖^2/2) := by
  rw [speed,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  unfold mass rest restEnergy light
  ring

/-- No angular power or number change, including at momentum zero. -/
theorem lap_zero {h : Space → ℝ} (r : ∀ p q, ‖p‖^2 = ‖q‖^2 → h p = h q)
    (p : Space) : Bath.AngleTest.lap h p = 0 := by
  have eq (i : Fin 3) : Bath.AngleTest.curve h i p = fun _ => h p := by
    funext s
    exact r _ _ (Bath.turn_norm_sq s (i,true) p)
  simp [Bath.AngleTest.lap,eq]

theorem lap_kinetic (i : Fin 4) (p : Space) : Bath.AngleTest.lap (kinetic i) p = 0 := by
  apply lap_zero
  intro u v e
  rw [kinetic,kinetic,Capped.labWeight,Capped.labWeight,Capped.shellEnergy,Capped.shellEnergy,e]

/-- Momentum in keV/c, charge in coulombs, electric and magnetic fields in SI. -/
def force (q : ℝ) (i : Fin 4) (E B p : Space) :=
  (light/Fusion.keV*q) • (E + cross (speed i p) B)

theorem derivative (i : Fin 4) (p v : Space) :
    fderiv ℝ (kinetic i) p v = Fusion.keV/light*⟪speed i p,v⟫ := by
  have a := rest_pos i
  have f := (hasFDerivAt_id (𝕜 := ℝ) p).norm_sq
  have g := ((f.const_add (rest i ^ 2)).sqrt (by dsimp; positivity)).sub_const (rest i)
  have h : HasFDerivAt (kinetic i) _ p := g.const_mul Fusion.keV
  rw [h.fderiv]
  simp [speed,Capped.speedField,Capped.shellEnergy,real_inner_smul_left,light]
  ring

/-- Taking the work moment leaves just the electric power, with the physical velocity. -/
theorem electric (q : ℝ) (i : Fin 4) (E B p : Space) :
    fderiv ℝ (kinetic i) p (force q i E B p) = q*⟪E,speed i p⟫ := by
  rw [derivative,force,real_inner_smul_right,inner_add_right,inner_cross_left_self,
    real_inner_comm E,light,Fusion.keV]
  ring

end SI
end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
