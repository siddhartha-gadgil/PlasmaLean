/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorRun

/-! # Local phase distance from translated profiles -/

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
namespace Matched.Resolved
open Pulse.Exterior RelBackground Column Pulse.Discrepancy.Exterior


open PlanarCap

theorem phase_limit (b : ℕ → Space) {f : ℕ → Total} {A P₀ : ℝ}
    {H : ℕ → Species.Phase → ℝ} {Y : Pulse.Exterior.Profile}
    (law : ∀ n, ∀ᵐ p ∂ν, f n p = H n p)
    (meas : ∀ n, Continuous (H n))
    (cap : ∀ n p, H n p ∈ Icc (0:ℝ) A)
    (off : ∀ n p, H n p ≠ 0 → ‖p.2.2‖ ≤ P₀)
    (lim : ∀ x i p, Tendsto (fun n => H n (b n + x,i,p)) atTop (𝓝 (Y i (0,p))))
    (J : ℝ) (_pj : 0 < J) :
    Tendsto (fun n => phaseDistance (b n) 0 J (f n) Y 0) atTop (𝓝 0) := by
  let D := ball (0:Space) J ×ˢ (univ : Set Species.Momentum)
  let K := closedBall (0:Space) J ×ˢ
    ((univ : Set (Fin 6)) ×ˢ closedBall (0:Space) P₀)
  let G (n : ℕ) (z : Species.Phase) := H n (PlanarCap.shifted (b n) z)
  let W (z : Species.Phase) := value Y 0 z.2
  have l (z : Species.Phase) : Tendsto (fun n => G n z) atTop (𝓝 (W z)) :=
    lim z.1 z.2.1 z.2.2
  have m (n : ℕ) : Measurable (G n) :=
    ((meas n).comp (show Continuous (PlanarCap.shifted (b n)) by unfold PlanarCap.shifted; fun_prop)).measurable
  have g : Measurable W := measurable_of_tendsto_metrizable m (tendsto_pi_nhds.mpr l)

  let R (n : ℕ) (z : Species.Phase) := ‖G n z - W z‖ ^ 2
  have e (n : ℕ) : phaseDistance (b n) 0 J (f n) Y 0 = ∫ z in D, R n z ∂ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae ((shift_mp (b n)).quasiMeasurePreserving.ae (law n))]
      with z h
    unfold R G W
    rw [h]
  have a : IsCompact K := (isCompact_closedBall _ _).prod
    (isCompact_univ.prod (isCompact_closedBall _ _))
  have d : MeasurableSet D := measurableSet_ball.prod MeasurableSet.univ
  have i : Integrable (K.indicator (fun _ => A^2)) (ν.restrict D) :=
    ((integrableOn_const a.measure_lt_top.ne).integrable_indicator a.measurableSet).restrict
  have z (n : ℕ) : ∀ᵐ x ∂ν.restrict D, ‖R n x‖ ≤ K.indicator (fun _ => A^2) x := by
    filter_upwards [ae_restrict_mem d] with x hx
    by_cases q : ‖x.2.2‖ ≤ P₀
    · have h : x ∈ K :=
        ⟨ball_subset_closedBall hx.1,mem_univ _,mem_closedBall_zero_iff.mpr q⟩
      have v (r : ℕ) : G r x ∈ Icc 0 A := cap r _
      have w := isClosed_Icc.mem_of_tendsto (l x) (Eventually.of_forall v)
      unfold R
      rw [indicator_of_mem h,Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _) _
      rw [Real.norm_eq_abs,abs_le]
      exact ⟨by linarith [(v n).1,w.2],by linarith [(v n).2,w.1]⟩
    have t (r : ℕ) : G r x = 0 :=
      Classical.byContradiction fun h => q (off r (PlanarCap.shifted (b r) x) h)
    have w : W x = 0 := tendsto_nhds_unique (l x)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun r => (t r).symm))
    have j : x ∉ K := fun a => q (mem_closedBall_zero_iff.mp a.2.2)
    simp [R,t,w,j]
  have y (x : Species.Phase) : Tendsto (fun n => R n x) atTop (𝓝 0) := by
    simpa only [R, sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using
      (((l x).sub_const (W x)).norm.pow 2)
  simp_rw [e]
  simpa only [integral_zero,R,Pi.sub_apply] using tendsto_integral_of_dominated_convergence _
    (fun n => (((m n).sub g).norm.pow_const 2).aestronglyMeasurable) i z
    (ae_of_all _ y)

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
