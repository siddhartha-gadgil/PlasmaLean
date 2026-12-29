/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteRay

/-! # Reduced-density thermal balance in physical seconds -/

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
open scoped ContDiff ENNReal


namespace Device

open Bath.Burn.Rel.Einstein Grey

open Brightness
variable {τ b a c t ρ : ℝ} {d : Device τ b} {W : Set Space} {s : SI.System W} {m : Medium} {z : Space}

/-- Net microscopic exchange per initial electron per physical second,
evaluated at the physical point corresponding to the original t,z. -/
def diluteNet {W : Set Space} (d : Device τ b) (a : ℝ) (s : SI.System W)
    (ρ : ℝ) (μ : Measure ℝ) (w t : ℝ) (z : Space) :=
  let B := (a^2)⁻¹ • s.B t z
  let f := ENNReal.ofReal ((a^2)⁻¹) • SI.phase (s.u 2) t z
  a^2 * (Gyro.observed B f - returnPower (Einstein.spectrum B (Hue.scaled μ ‖B‖))
    (d.diluteColour a ρ w) f)

theorem DiluteReading.net (h : d.DiluteReading a s m ρ t z) (ha : 0 < a)
    {μ : Measure ℝ} (e : Dipole.Observer μ) (q : Space → ℝ) :
    d.diluteNet a s ρ μ (Tint.mean m q t z) t z = Tint.loss m q t z/a^2 := by
  obtain ⟨u,v⟩ := h.per_second ha
  unfold diluteNet
  dsimp only
  rw [mul_sub,u,v e,Tint.loss]
  ring

theorem DiluteReading.thermal (h : d.DiluteReading a s m ρ t z) (ha : 0 < a)
    (ht : t ∈ Icc 0 10) {μ : Measure ℝ} (e : Dipole.Observer μ) (q : Space → ℝ)
    (x : Zone d.a c 1) :
    HasDerivWithinAt (fun u => x.thermal (u/a^2))
      ((3*x.s.energy t - x.loss t - x.control.B t)/a^2 -
        d.diluteNet a s ρ μ (Tint.mean m q t z) t z -
        (x.control.C t - Tint.loss m q t z)/a^2)
      (Icc 0 (a^2*10)) (a^2*t) := by
  rw [h.net ha e q]
  have w : 0 < a^2 := by positivity
  have j : MapsTo (fun u : ℝ => u/a^2) (Icc 0 (a^2*10)) (Icc 0 10) :=
    fun u hu => ⟨div_nonneg hu.1 w.le,(div_le_iff₀ w).mpr (hu.2.trans_eq (mul_comm _ _))⟩
  let D := 3*x.s.energy t - x.loss t - x.control.B t - x.control.C t
  have p : HasDerivWithinAt x.thermal D (Icc 0 10) (a^2*t/a^2) := by
    rw [mul_div_cancel_left₀ _ w.ne']
    exact x.book.thermal t ht
  have f : HasDerivAt (fun u : ℝ => u/a^2) (1/a^2) (a^2*t) :=
    (hasDerivAt_id' _).div_const _
  convert p.comp (a^2*t) f.hasDerivWithinAt j using 1
  · rfl
  unfold D
  ring

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
