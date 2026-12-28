/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorLimit

/-! # Unit-period SI conversion over angular sectors -/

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


variable {amp scale budget : ℕ → ℝ} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}


variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle w.W C Λ tol)
    (A : Space → Space)

/-- SI current relative to an active winding. Its test has unit period. -/
def detectorRatio (i : Fin w.n) (t : ℝ) := currentSI r A t / w.windingAmp ε Λ i

/-- Electric displacement divided by the same winding amplitude. -/
def detectorCharge (i : Fin w.n) (t : ℝ) := polarizationSI r A t / w.windingAmp ε Λ i

theorem detector_balance (pe : 0 < ε) (pl : 0 < Λ)
    (h : Probe w.v Λ (Conduction.scale Λ A)) (supp : ∀ z ∉ w.W, A z = 0)
    (i : Fin w.n) {t : ℝ} (ht : t ∈ Icc 0 10) :
    detectorCharge r A i t = -(∫ s in Ioc 0 t, detectorRatio r A i s) := by
  rw [detectorCharge,polarization_restore r supp ht,
    balance r w.wall pl h ht,intervalIntegral.integral_of_le ht.1]
  unfold detectorRatio
  simp_rw [current_restore r pe,integral_div,integral_const_mul]
  ring

theorem detector_eq (pe : 0 < ε) (pl : 0 < Λ) (i : Fin w.n) (t : ℝ) :
    detectorRatio r A i t = pressureUnit / w.amps i * volumeTest Λ (density r t) A := by
  rw [detectorRatio,current_restore r pe,Device.windingAmp,currentFactor,magneticUnit,
    ← (units pe).1,volumeTest,current]
  simp_rw [Conduction.scale,real_inner_smul_right,integral_const_mul]
  by_cases p : w.amps i = 0
  · simp [p]
  have l := light_pos
  have e := electric_pos pe
  field_simp

theorem detector_integrable (pe : 0 < ε) (pl : 0 < Λ)
    (c : Continuous A) (k : HasCompactSupport A) (i : Fin w.n) (t : ℝ) :
    IntegrableOn (detectorRatio r A i) (Ioc 0 t) := by
  rw [show detectorRatio r A i = fun s => pressureUnit / w.amps i *
    volumeTest Λ (density r s) A from funext (detector_eq r A pe pl i)]
  exact (volume_test_integrable r pl c k t).const_mul _

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
