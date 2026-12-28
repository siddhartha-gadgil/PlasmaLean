/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarWeakForm

/-! # Physical conduction and displacement for the weak meridian -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}



variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle w.W C Λ tol)
    (a : MeridionalForm w)

/-- Signed conduction current in amperes against the unit-period
meridional form. The unscaled longitude one-form has period 2π. -/
def weakSI (t : ℝ) := currentSI r a.A t / (2*π)

/-- Electric displacement in coulombs against the same weak cut. -/
def weakCharge (t : ℝ) := polarizationSI r a.A t / (2*π)

def weakRatio (i : Fin w.n) (t : ℝ) := weakSI r a t / w.windingAmp ε Λ i

def chargeRatio (i : Fin w.n) (t : ℝ) := weakCharge r a t / w.windingAmp ε Λ i

theorem weak_balance (pe : 0 < ε) (pl : 0 < Λ)
    (h : Probe w.v Λ (Conduction.scale Λ a.A)) {t : ℝ} (ht : t ∈ Icc 0 10) :
    weakCharge r a t = -(∫ s in Ioc 0 t, weakSI r a s) := by
  rw [weakCharge,polarization_restore r a.reference.supp ht,
    balance r w.wall pl h ht,intervalIntegral.integral_of_le ht.1]
  unfold weakSI
  simp_rw [current_restore r pe,integral_div,integral_const_mul]
  ring

theorem weak_displacement (pe : 0 < ε) (pl : 0 < Λ)
    (h : Probe w.v Λ (Conduction.scale Λ a.A)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), HasDerivAt (weakCharge r a) (-weakSI r a t) t := by
  filter_upwards [physical_displacement r w.wall pe pl h a.reference.supp] with t d
  rw [weakSI,← neg_div]
  exact d.div_const (2*π)

theorem weak_ratio_balance (pe : 0 < ε) (pl : 0 < Λ)
    (h : Probe w.v Λ (Conduction.scale Λ a.A)) (i : Fin w.n) {t : ℝ}
    (ht : t ∈ Icc 0 10) :
    chargeRatio r a i t = -(∫ s in Ioc 0 t, weakRatio r a i s) := by
  unfold chargeRatio weakRatio
  rw [weak_balance r a pe pl h ht,integral_div,neg_div]

theorem weak_ratio_eq (pe : 0 < ε) (pl : 0 < Λ) (i : Fin w.n) (t : ℝ) :
    weakRatio r a i t = (pressureUnit / w.amps i / (2*π)) *
      volumeTest Λ (density r t) a.A := by
  rw [weakRatio,weakSI,current_restore r pe,Device.windingAmp,currentFactor,magneticUnit,
    ← (units pe).1,volumeTest,current]
  simp_rw [Conduction.scale,real_inner_smul_right,integral_const_mul]
  by_cases p : w.amps i = 0
  · simp [p]
  have l := light_pos
  have e := electric_pos pe
  have u := Real.pi_pos
  field_simp

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
