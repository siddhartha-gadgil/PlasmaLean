/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicDefect

/-! # Coupled estimate for a rotated fuel slot -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


open scoped ENNReal
namespace Isotropic
open Pulse.Exterior RelBackground Column Pulse.Discrepancy.Exterior


open Rel.Kernel.Local Rel.Kernel.Local.Reaction


variable {b : Calibrated} {s : Sensors} {P : Parameters} {Q : ℝ}
    {u : Fin 6 → Space → ℝ} {V : ℝ → Cell}

variable {Y D : ℝ → Space → ℝ} {i j : Fin 6} {k : Space × Space → ℝ} {M : ℝ}

/-- Loss-only right hand side at the unclipped representative. -/
def sink (L f : ℝ → Space → ℝ) (t : ℝ) (x : Space) := -(L t x * f t x)

theorem sink_cont {L f : ℝ → Space → ℝ} (l : Regular L)
    (c : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry (sink L f)) :=
  (l.joint.mul c).neg

theorem sink_deriv {L : ℝ → Space → ℝ} (l : Regular L) (z : Space → ℝ) (x : Space)
    (t : ℝ) : HasDerivAt (fun s => linear (fun _ _ => 0) L z s x)
      (sink L (linear (fun _ _ => 0) L z) t x) t := by
  simpa only [zero_sub,sink] using linear_derivative Regular.zero l z t x

theorem sink_gap (e : Action) (r : Track b s P Q u V)
    (f : Packet V i D) (w : Packet V j Y) (a : BoundedPair k M) (p : 0 ≤ M)
    (rot : ∀ x y, k (e x,e y) = k (x,y))
    (l : Regular (attenuation b s V k j)) :
    ∃ B ≥ (0:ℝ), ∀ t ∈ Icc 0 10,
      ‖gap e Q (sink_cont l f.smooth.continuous) t‖ ≤
        B * max ‖gap e Q f.smooth.continuous t‖ ‖gap e Q w.smooth.continuous t‖ := by
  let L := attenuation b s V k j
  let S := closedBall (0:Space) Q
  have ac := (isCompact_Icc (a:=(0:ℝ)) (b:=10)).prod (isCompact_closedBall (0:Space) Q)
  obtain ⟨A,hA⟩ := ac.exists_bound_of_continuousOn l.joint.continuousOn
  obtain ⟨C,hC⟩ := ac.exists_bound_of_continuousOn f.smooth.continuous.continuousOn

  have pv : 0 ≤ volume.real S := ENNReal.toReal_nonneg
  let B := |A| + M * volume.real S * |C|
  have pb : 0 ≤ B := by unfold B; positivity
  refine ⟨B,pb,?_⟩
  intro t ht
  let m := max ‖gap e Q f.smooth.continuous t‖ ‖gap e Q w.smooth.continuous t‖
  have pm : 0 ≤ m := le_max_of_le_left (norm_nonneg _)
  apply (ContinuousMap.norm_le _ (mul_nonneg pb pm)).mpr
  intro x
  let y := x.val
  have hx : y ∈ S := x.property
  have ha : ‖L t (e y)‖ ≤ |A| :=
    (hA (t,e y) ⟨ht,rotateBall e Q hx⟩).trans (le_abs_self _)
  have hc : ‖D t y‖ ≤ |C| :=
    (hC (t,y) ⟨ht,hx⟩).trans (le_abs_self _)
  have hr : ‖D t (e y) - D t y‖ ≤ m :=
    ((gap e Q f.smooth.continuous t).norm_coe_le_norm x).trans (le_max_left _ _)
  have hl : ‖L t (e y) - L t y‖ ≤ M * (volume.real S * m) :=
    (attenuation_gap e r w a p rot t ht y).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_right _ _) pv) p)
  change ‖-(L t (e y) * D t (e y)) - -(L t y * D t y)‖ ≤ B * m
  rw [show -(L t (e y) * D t (e y)) - -(L t y * D t y) =
    -(L t (e y) * (D t (e y) - D t y) + (L t (e y) - L t y) * D t y) by ring,norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add
    (mul_le_mul ha hr (norm_nonneg _) (abs_nonneg _))
    (mul_le_mul hl hc (norm_nonneg _) (mul_nonneg p (mul_nonneg pv pm)))).trans
      (by unfold B; exact le_of_eq (by ring))

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
