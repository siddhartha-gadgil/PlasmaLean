/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKineticGate

/-! # Product tests for local three-dimensional kinetic limits -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open Kernel.Local.Reaction Planar
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

variable {T e L b : ℝ} {d : Calibrated} {P : Parameters} {ν : Fin 6 → Space → ℝ}
    {E B : ℝ × Space → Space} {u₀ : Space → Cell} {g : Fin 6 → Spacetime → Space → ℝ}
    {ψ : ℝ × Space → ℝ} {f : Species.Momentum → ℝ}
variable {s : Rel.Transfer.Sensors}

theorem transport_stable (j : Kinetic.Probe f) {u : Cell} (h : StoppedCell P s L u)
    {C ε : ℝ} (p : 0 ≤ C) (pe : 0 ≤ ε)
    (b : ∀ D, ‖movingPart f u D‖ ≤ C * ‖D‖) (E B : Space)
    {φ ξ : TestDomain → ℝ} {z : TestDomain} (D : ‖fderiv ℝ ξ z‖ ≤ 1)
    (l : ‖fderiv ℝ φ z - fderiv ℝ ψ z‖ ≤ 2*ε)
    (a : |φ z - ψ z| ≤ ε * |ξ z|) :
    ‖-transport3 f e E B ν u φ z - -transport3 f e E B ν u ψ z‖ ≤
      ε * (3*C + ‖-transport3 f e E B ν u ξ z‖) := by
  let m := movingPart f u
  let g := integralTest (Kinetic.action e E B ν f) u
  have i := (b _).trans (mul_le_mul_of_nonneg_left D p)
  rw [mul_one] at i
  have k := (b _).trans (mul_le_mul_of_nonneg_left l p)
  rw [← moving_linear j h] at k
  have y : ‖g*ξ z‖ ≤ ‖m (fderiv ℝ ξ z) + g*ξ z‖ + C := by
    simpa [m,add_sub_cancel_right] using (norm_le_norm_add_norm_sub
      (m (fderiv ℝ ξ z) + g*ξ z) (g*ξ z)).trans
        (add_le_add le_rfl (show ‖m (fderiv ℝ ξ z) + g*ξ z - g*ξ z‖ ≤ C by
          rw [add_sub_cancel_right]; exact i))
  have u1 : ‖g * (φ z - ψ z)‖ ≤ ε * (‖m (fderiv ℝ ξ z) + g*ξ z‖ + C) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left y pe)
    rw [norm_mul,norm_mul,mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left a (norm_nonneg _)
  rw [neg_sub_neg,norm_sub_rev,norm_neg]
  change ‖m (fderiv ℝ φ z) + g*φ z - (m (fderiv ℝ ψ z) + g*ψ z)‖ ≤
    ε * (3*C + ‖m (fderiv ℝ ξ z) + g*ξ z‖)
  rw [add_sub_add_comm,← mul_sub]
  exact (norm_add_le _ _).trans ((add_le_add k u1).trans_eq (by ring))

theorem off_transport {z : TestDomain} {u : Cell} {E B : Space}
    (k : ∀ y, ψ y ≠ 0 → ‖y.2‖ < b) (a : b < ‖z.2‖) :
    transport3 f e E B ν u ψ z = 0 := by
  apply transport3_off (E:=fun _ => E) (B:=fun _ => B)
  filter_upwards [continuous_snd.norm.continuousAt.eventually (lt_mem_nhds a)] with y hy
  exact not_ne_iff.mp fun ne => not_lt.mpr (k y ne).le hy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
