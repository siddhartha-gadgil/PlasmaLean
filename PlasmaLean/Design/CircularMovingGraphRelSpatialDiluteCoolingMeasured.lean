/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteCoolingDevice

/-! # A cyclotron escape diagnostic on measured cells in the protected core -/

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


open Device
namespace Cooling

variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

open Conduction

variable {ρ A t f₀ : ℝ}


/-- Each fixed time has a common full-volume set for all fractions.
The loss law is the same cold-electron channel as the controller. -/
theorem measured (rec : d.Record p o draw E₀ B₀ Z F r) (hc : P.c = c)
    (hq : P.q = 0.01) (h : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ z ∂volume.restrict (quietCore d.v (SI.light*Λ)),
      ∀ f ∈ Icc (0:ℝ) 1, f * ‖r.system.B t z‖^2 ≤ 0.89 →
      Accepts d.a.p P (r.phase t z) (unit * (f * gyroReading r.system t z)) := by
  have u := quiet_open d.v (mul_pos light_pos rec.protected_core.positive)
  filter_upwards [ae_restrict_mem u.measurableSet,ae_restrict_of_ae (r.phase_off h),
    rec.gyro_read h] with z e j v f pf b
  have a : z ∉ collar d.v (SI.light*Λ) (SI.light*13) := fun hz =>
    e.2 (cthickening_mono (by norm_num [SI.light] : SI.light*13 ≤ SI.light*23) _ hz)
  rw [(j a).first e.1,v]
  have m : f * ‖r.system.B t z‖^2 ∈ Icc (0:ℝ) 0.89 :=
    ⟨mul_nonneg pf.1 (sq_nonneg _),b⟩
  simpa only [one_mul,mul_left_comm f] using cyclotron (inventory x) hc hq h m

end Cooling

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
