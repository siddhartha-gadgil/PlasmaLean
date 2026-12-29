/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinRecoil

/-! # Thermal margins and controlled exchange for the broader band -/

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


namespace Brightness

open Bath.Burn.Rel.Einstein Grey

open Conduction Bath

variable {F : Space → ℝ} {N ρ Λ t : ℝ}
    (cf : Continuous F) (p : 0 < N) (lo : ∀ z, 4 ≤ F z)
    (a : SlowlyVarying ρ Λ F) {z : Space} (hz : z ∈ axisTube (ρ/2) Λ)
    {u J : ℝ} {prep : Preparation} (x : Zone prep u J)

include p in
theorem allowed (i : N ≤ 0.036) :
    source x.control N 0 ∈ Ioc (0:ℝ) 0.65 := by
  have j := launch_temperature x.control
  exact ⟨mul_pos p (lt_trans (by norm_num) j.1),
    le_trans (mul_le_mul i j.2.le (le_trans (by norm_num) j.1.le) (by norm_num)) (by norm_num)⟩

include p lo a hz in
theorem reserve (i : N ≤ 0.036) :
    let m := transfer x.control N cf
    let q := source x.control N 0
    Gyro.Split x (fun t => m.loss q t z) ∧ m.loss q 0 z = 0 ∧
      ∀ t ∈ Icc (0:ℝ) 10, 0 < m.returned q t z ∧ |m.loss q t z| ≤ 24.08*N ∧
        0.03 < x.control.B t + m.loss q t z ∧ 7.94 < x.control.C t - m.loss q t z ∧
        (∫ n, m.exchange q t z (Grey.velocity n) ∂isotropic) = m.loss q t z := by
  intro m q
  have g := controlled x.control cf p lo
  have j (t : ℝ) (ht : t ∈ Icc 0 10) : |m.loss q t z| ≤ 24.08*N :=
    interior_loss x.control cf p lo a hz ht
  have w (t : ℝ) (ht : t ∈ Icc 0 10) : 7.94 < x.control.C t - m.loss q t z := by
    linarith only [i,(abs_le.mp (j t ht)).2,Gyro.cooling_floor x.control ht]
  refine ⟨Gyro.rebook x (g.loss_cont z) ?_,g.initial_loss z,?_⟩
  · intro t ht
    linarith only [w t ht]
  intro t ht
  refine ⟨mul_pos (g.positive t ht z) (mean_positive g ht z),
    j t ht,?_,w t ht,(g.net ht z).2⟩
  linarith only [i,(abs_le.mp (j t ht)).1,free_free x.control ht]

/-- The 5000 T cap is sufficient for this estimate, independent
of the minimum field and the details of the line profile. -/
theorem moderate {m M : ℝ} (a : 0 < m) (b : m ≤ M) (cap : M ≤ 5000^2) :
    modes (lowEdge m) (highEdge M) ≤ 0.036 := by
  have g : Real.sqrt M ≤ 5000 := Real.sqrt_le_iff.mpr ⟨by norm_num,cap⟩
  exact (count_bounds a b).2.trans (le_trans (b:=2.85e-13*5000^3) (by gcongr) (by norm_num))


end Brightness
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
