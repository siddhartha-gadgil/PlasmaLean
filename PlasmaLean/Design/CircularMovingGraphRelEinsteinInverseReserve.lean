/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinInverseRay

/-! # Energy reserve and angular balance for inverse-frequency light -/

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
namespace Tint

open Bath

variable (c : Rel.Control) {F : Space → ℝ} {N ρ Λ t : ℝ}
    (cf : Continuous F) (p : 0 < N) (lo : ∀ z, 2 ≤ F z)
open Conduction

variable (a : Nearby N ρ Λ F) {z : Space} (hz : z ∈ axisTube (ρ/2) Λ)
    (w : N*F z ≤ 0.04)

include p lo a hz w


theorem mean_positive (h : t ∈ Icc (0:ℝ) 10) :
    0 < mean (transfer c N cf) (seed c N F) t z := by
  have k (n : Direction) := ray_bounds c cf p lo a hz w h (velocity_norm n).le
  have i := integrable _ _ (seed_continuous c cf N) (angular_bound c cf p lo a hz w) h
  apply (integral_pos_iff_support_of_nonneg
    (fun n => (k n).1.le) i).mpr
  have j : Function.support (fun n =>
      ray (transfer c N cf) (seed c N F) t z (Grey.velocity n)) = univ :=
    eq_univ_of_forall fun n => (k n).1.ne'
  rw [j,measure_univ]
  exact zero_lt_one

variable {prep : Preparation} {u J : ℝ} (x : Zone prep u J)

theorem reserve :
    let m := transfer x.control N cf
    let q := seed x.control N F
    Gyro.Split x (fun t => loss m q t z) ∧ loss m q 0 z = 0 ∧
      ∀ t ∈ Icc (0:ℝ) 10, 0 < m.rate t z * mean m q t z ∧ |loss m q t z| ≤ 0.7872 ∧
        0.11 < x.control.B t + loss m q t z ∧ 8.02 < x.control.C t - loss m q t z ∧
        (∫ n, m.emission t z - m.rate t z * ray m q t z (Grey.velocity n) ∂isotropic) =
          loss m q t z := by
  intro m q
  have i := angular_bound x.control cf p lo a hz w
  have b := seed_continuous x.control cf N
  have j (t : ℝ) (ht : t ∈ Icc 0 10) : |loss m q t z| ≤ 0.7872 :=
    (interior_loss x.control cf p lo a hz w ht).trans (by linarith only [w])
  have f (t : ℝ) (ht : t ∈ Icc 0 10) : 8.02 < x.control.C t - loss m q t z := by
    linarith only [(abs_le.mp (j t ht)).2,Gyro.cooling_floor x.control ht]
  refine ⟨Gyro.rebook x (loss_cont m q b i) ?_,?_,?_⟩
  · intro t ht
    linarith only [f t ht]
  · rw [loss,initial,sub_eq_zero]
    exact balance x.control cf p (by norm_num) z
  intro t ht
  refine ⟨mul_pos (positive x.control cf p lo ht z) (mean_positive x.control cf p lo a hz w ht),
    j t ht,?_,f t ht,power_balance m q b i ht⟩
  linarith only [(abs_le.mp (j t ht)).1,free_free x.control ht]


end Tint

end Brightness
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
