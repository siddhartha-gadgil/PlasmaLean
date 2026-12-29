/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGrossGeometry

/-! # Pressure and support force a minimum mean speed in the calibrated electron mixture -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Dilute.FirstFlux
open Rel.Kernel Rel.Kernel.Local Rel.Transfer
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
namespace CrossingSize
variable {t : ℝ} {a₀ : Preparation} {n : ℝ}

local notation "mₑ" => restEnergy Bosch.electron

theorem speed_from_pressure {C P : ℝ} (p : Rel.Profile mₑ C)
    (pc : 0 ≤ C) (q : 0 ≤ P) (r : C*(2*511+C) ≤ P^2) :
    2*p.pressure ≤ P * number p.law mₑ := by
  have em : 0 < mₑ := by linarith only [mass_bounds.1]
  have law := profile_law p em
  have hi := p.support.mono (fun _ i => i.2)
  rw [← law.moment,pressureMoment,Dilute.FirstFlux.number,← integral_const_mul,← integral_const_mul]
  apply integral_mono_ae ((pressure_int law em hi).const_mul _) (law.integrable.norm.const_mul _)
  filter_upwards [p.support] with x k
  rw [pressure_speed em]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) q).mp
  rw [shell_id (m:=mₑ)]
  exact (mul_le_mul k.2 (by linarith only [k.2,mass_bounds.2.1] :
    2*mₑ + shellK mₑ x ≤ 2*511+C) (by linarith only [em,k.1]) pc).trans r

theorem components (h : a₀.Sharp) :
    26/121 ≤ number a₀.p.low.law mₑ ∧ 62/190 ≤ number a₀.p.high.law mₑ := by
  let l : Rel.Profile mₑ 14 := ⟨a₀.p.low.density,h.1,a₀.p.low.unit⟩
  let u : Rel.Profile mₑ 34 := ⟨a₀.p.high.density,h.2,a₀.p.high.unit⟩
  have a := speed_from_pressure (P:=121) l (by norm_num) (by norm_num) (by norm_num)
  have b := speed_from_pressure (P:=190) u (by norm_num) (by norm_num) (by norm_num)
  change 2*a₀.p.low.pressure ≤ 121 * number a₀.p.low.law mₑ at a
  change 2*a₀.p.high.pressure ≤ 190 * number a₀.p.high.law mₑ at b
  rw [a₀.p.lo] at a
  rw [a₀.p.hi] at b
  constructor <;> linarith only [a,b]

/-- The speed is normalized by c, at every instant of the pulse.
The 14 and 34 keV support caps apply separately to the two components. -/
theorem electron_speed (x : Zone v.a c 1) (ht : t ∈ I) :
    0.238 < number (x.electrons ht) mₑ := by
  have f : Continuous (Dilute.FirstFlux.speed mₑ) := by
    have a (p : Space) : 0 < mₑ + shellK mₑ p := by
      linarith only [mass_bounds.1,shellK_nonneg mₑ p]
    unfold Dilute.FirstFlux.speed Rel.Profile.speedVector
    exact ((continuous_const.add (show Continuous (shellK mₑ) by
      unfold shellK; fun_prop)).inv₀ (fun _ => (a _).ne') |>.smul continuous_id).norm
  have e : number (x.electrons ht) mₑ =
      mix (x.control.u t) (number v.a.p.low.law mₑ) (number v.a.p.high.law mₑ) :=
    blend_test v.a.p (x.control.inside ht) f
  have j : 16.74 < x.control.u t := (x.control.readout ht).range.1
  have u := x.control.inside ht
  obtain ⟨l,k⟩ := components v.sharp
  have a := mul_le_mul_of_nonneg_left l (by linarith only [u.2] : 0 ≤ 1-(x.control.u t-13)/18)
  have b := mul_le_mul_of_nonneg_left k (by linarith only [j] : 0 ≤ (x.control.u t-13)/18)
  rw [e,mix]
  linarith only [a,b,j]

end CrossingSize

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
