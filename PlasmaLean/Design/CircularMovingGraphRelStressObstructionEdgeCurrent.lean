/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionEdgeThreshold

/-! # Trace bounds for the physical flux on both sides of the outer interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

open MaxwellGroup Column MeteredRun

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

variable {κ : ℝ} {X : Space} {J : ℝ → Space → Space}
    (pκ : 0 < κ) (flux : ∀ t z Y, ⟪Y,J t z⟫ = κ * r.stressSI t X Y z)

/-- The scalar-error threshold is measurable for every time slice. -/
theorem error_meas (op : IsOpen W) (mh : Measurable H) (he : 0 < ε)
    (sg : ∀ D, Sample.Singular D rate) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) :
    Measurable (fun z => |scalarSI r t z - scalarSI r 0 z|) := by
  obtain ⟨M,ρ,S,J,κ,b,p,e⟩ := scalar_balance r op mh he sg
  have m (u : ℝ) (hu : u ∈ Icc (0:ℝ) 10) : Measurable (scalarSI r u) := by
    have w : scalarSI r u = fun z => κ⁻¹ * ρ u z := by
      funext z
      rw [e,inv_mul_cancel_left₀ p.ne']
    rw [w]
    exact measurable_const.mul (b.density u hu).1
  simp_rw [← Real.norm_eq_abs]
  exact ((m t ht).sub (m 0 ⟨le_rfl,b.duration⟩)).norm

include pκ flux

/-- A small scalar exterior error forces a small *entire* momentum
row, with the explicit multiplier 3κ‖X‖. -/
theorem exterior_row (t : ℝ) (z : Space) {η : ℝ} (pe : 0 ≤ η) (e : scalarSI r t z ≤ η) :
    ‖J t z‖ ≤ (3 * κ * ‖X‖) * η := by
  by_cases h : ‖J t z‖ = 0
  · rw [h]
    positivity
  have k := mixed_charged (packed r t (Spatial.back z)) X (J t z)
  change ‖r.stressSI t X (J t z) z‖ ≤ ‖X‖*‖J t z‖ * (3 * scalarSI r t z) at k
  have v := (flux t z (J t z)).trans_le
    (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) k) pκ.le)
  rw [real_inner_self_eq_norm_sq] at v
  apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))).mp
  have j := mul_le_mul_of_nonneg_left e (show 0 ≤ ‖J t z‖ * (3*κ*‖X‖) by positivity)
  linarith only [v,j]

/-- If the scalar falls by at most half the launch floor, the flux
still has a strictly positive component in the fixed test direction. -/
theorem interior_row (hx : X ≠ 0) {b : ℝ} (pb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t z, b ≤ scalarSI r t z → δ ≤ ⟪X,J t z⟫ := by
  obtain ⟨δ,p,h⟩ := coercive hx (P.A+10*N) L pb
  refine ⟨κ * δ,mul_pos pκ p,?_⟩
  intro t z a
  rw [flux]
  exact mul_le_mul_of_nonneg_left (h (packed r t (Spatial.back z)) a) pκ.le

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
