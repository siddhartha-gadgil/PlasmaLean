/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalWorkBound

/-! # A uniform work allowance for all prefixes at large device sizes -/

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


namespace Withdrawal
open PhotonCost Conduction Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup

variable {τ b c ε Λ tol t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)

/-- Any prescribed positive work error per reference electron per second
is achieved simultaneously on all subintervals starting at launch. -/
theorem small_work (d : Device τ b) (P : Parameters) (N ε : ℝ)
    (hL : Q < L) (m : ∀ i, Measurable (rate i)) (sg : Sample.Singular L rate)
    {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ Λ : ℝ in atTop, ∀ {c : ℝ} {x : Zone d.a c 1} {y : Zone d.a c 0.9}
      {P₀ R C tol : ℝ} {s : Sensors} (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol),
      ∀ t ∈ Retain.I, |electricalWork r t| ≤
        δ * (coreMass d (SI.light*Λ) + shellMass d (SI.light*Λ)) * t := by
  obtain ⟨_,launch⟩ := d.cap
  obtain ⟨M,_,observe⟩ := CompleteRun.observed launch d.wall d.field_continuous.measurable
    hL m sg P N (chargeUnit ε)
  let K := workCeiling P N L (‖electricUnit ε‖ * M)
  have l : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop := tendsto_id.const_mul_atTop light_pos
  filter_upwards [observe,eventually_gt_atTop 0,l.eventually (relative_error d (K/3) p)]
    with Λ o pl size c x y P₀ R C tol s r t ht
  obtain ⟨v,h⟩ := o r.run (vessel d (SI.light*Λ))
  have z : ‖electricalWork r t‖ ≤ K * exposure d (SI.light*Λ) * |t-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le ht.1]
    intro u hu
    have i := Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self hu)
    exact work_slice r pl i (r.field_caps d.wall v h i).2.2.1
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] at z
  rw [show 3 * (K/3) = K by ring] at size
  exact z.trans (mul_le_mul_of_nonneg_right size ht.1)

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
