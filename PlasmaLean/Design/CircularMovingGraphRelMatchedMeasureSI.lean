/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureLarge

/-! # Physical event and deposition units on a measured region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}
open Rel.Kernel.Local.Reaction
open Rel.Transfer.Sensors (shift)
open Flight MaxwellGroup RelJump
variable {P : Rel.Kernel.Local.Reaction.Parameters} {s : Rel.Transfer.Sensors}
  {P₀ R N Q A B δ : ℝ} {k : MaxwellGroup.Kernel}
  {pw : 0 < w} {pl : 0 < Λ} {p : (0:ℝ) ≤ 10}
  {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
  {V : ℝ → Cell}


open Average (Spacetime)
open Pulse.Discrepancy
open LaunchCap

open Pulse.Transport Pulse.Every
open Column.Sheet
open Stability (slabMeasure homogeneous slab_finite homogeneous_lp expanded AtTime CellsClose)
variable {D₀ : Set Space} {U : ℝ → Space → Cell}

open Column SheetRun
open Rel.Transfer (Sensors)
variable {M F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
  {W : Set Space} {S₀ : ℝ → Ray.MatrixField} {b₀ : Family J x e M 10}

open Rel.Transfer PhaseData

variable (g : Radials b₀ y L hi)
variable (d : BalancedPulse b₀ W S₀ w Λ L F hi rate)
variable {t : ℝ}

open Cuts
namespace Accounts
variable {b : Calibrated} {E₀ : Set Space}


/-- Initial electron count on a region given in metres. -/
def electrons (U : ℝ → Space → Cell) (E : Set Space) :=
  ∫ z in E, 10^20 * rawCount (Operation.restore U 0 z) 2

/-- Number of activated events, with space in metres and time in seconds. -/
def events (b : Calibrated) (P : Parameters) (U : ℝ → Space → Cell) (E : Set Space) (t : ℝ) :=
  ∫ s in (0:ℝ)..t, ∫ z in E, 10^20*Operation.events b P (Operation.restore U s z)

/-- Energy in keV passed from fast helium, before conversion to joules. -/
def deposited (b : Calibrated) (U : ℝ → Space → Cell) (E : Set Space) (t : ℝ) :=
  ∫ s in (0:ℝ)..t, ∫ z in E, 10^20*Operation.deposit b (Operation.restore U s z)

def unit := (10:ℝ)^20*SI.light^3
theorem unit_pos : 0 < unit := mul_pos (by norm_num) (pow_pos Spatial.light_pos _)

theorem electrons_eq (m : MeasurableSet E₀) :
    electrons U (Dilation.back SI.light ⁻¹' E₀) = unit * measuredStock U E₀ := by
  unfold electrons measuredStock unit
  rw [integral_const_mul,mul_assoc]
  exact congrArg ((10:ℝ)^20 * ·) (Stability.physical_integral m (fun z => rawCount (U 0 z) 2))

theorem events_eq (m : MeasurableSet E₀) (t : ℝ) :
    events b P U (Dilation.back SI.light ⁻¹' E₀) t = unit * Stability.burn b P U E₀ t := by
  unfold events Stability.burn
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [integral_const_mul,unit,mul_assoc]
  exact congrArg ((10:ℝ)^20 * ·) (Stability.physical_integral m (fun z => Operation.events b P (U s z)))

theorem deposited_eq (m : MeasurableSet E₀) (t : ℝ) :
    deposited b U (Dilation.back SI.light ⁻¹' E₀) t = unit * alphaEnergy b U E₀ t := by
  unfold deposited alphaEnergy
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [integral_const_mul,unit,mul_assoc]
  exact congrArg ((10:ℝ)^20 * ·) (Stability.physical_integral m (fun z => Operation.deposit b (U s z)))

theorem release_eq (E : Set Space) (t : ℝ) :
    (∫ s in (0:ℝ)..t, mass E (Operation.powers b P U).release s) =
      (17589 * Fusion.keV) * events b P U E t := by
  rw [events,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  change (∫ z in E, 10^20*Fusion.fusionEnergy*Operation.events b P (Operation.restore U s z)) = _
  rw [integral_const_mul,integral_const_mul,Fusion.fusionEnergy]
  ring

theorem alpha_eq (E : Set Space) (t : ℝ) :
    (∫ s in (0:ℝ)..t, mass E (Operation.powers b P U).alpha s) =
      Fusion.keV * deposited b U E t := by
  rw [deposited,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  change (∫ z in E, 10^20*Fusion.keV*Operation.deposit b (Operation.restore U s z)) = _
  rw [integral_const_mul,integral_const_mul]
  ring

end Accounts

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
