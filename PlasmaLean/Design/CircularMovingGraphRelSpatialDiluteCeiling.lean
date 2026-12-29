/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteEquations
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDilutePerformance
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteFamily

/-! # A physical field ceiling throughout the protected region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute


open Bath.Burn.Rel.Einstein Grey

variable {tol : ℝ}

variable {τ b c a : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 (Gyro.epsVac/a^2)
      (MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

open Conduction

open Bath
variable {ρ M t χ : ℝ} {G : Space → ℝ}
open Brightness PhotonCost Device

/-- Time and position here are both physical, on the extended clock. -/
def Ceiling {W : Set Space} (a ρ Λ Bmax : ℝ) (w : SI.System W) : Prop :=
  ∀ t ∈ Icc (0:ℝ) (a^2*10), ∀ z ∈ region (a^2) (axisTube ρ Λ),
    ‖field (a^2) w.B t z‖ < Bmax

theorem ceiling {Bmax : ℝ} (rec : d.Record p o draw E₀ B₀ Z F r)
    (ha : 0 < a) (env : MagneticEnvelope d Gyro.epsVac ρ Λ M G)
    (small : Real.sqrt M / a < Bmax) : Ceiling a ρ Λ Bmax r.system := by
  intro u hu z hz
  have ht := clock_time (sq_pos_of_pos ha) hu
  rw [field,physical_norm ha,← dilute_root ha env rec.protected_core.undisturbed ht hz]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt
    (env.upper _)) ha.le) small

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
