/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityCentral

/-! # Strong comparison on the momentum fibre -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

namespace Supremum

open Rel.Kernel Rel.Kernel.Local
variable {P : Parameters} {u v : Cell} {δ L C : ℝ}


/-- The bound is uniform over all six components including births. -/
def Close (u v : Cell) (δ : ℝ) := ∀ᵐ y ∂Species.μ, |u y-v y| ≤ δ

theorem Close.symm (p : Close u v δ) : Close v u δ :=
  p.mono fun _ k => (abs_sub_comm ..).le.trans k

theorem Close.one (p : Close u v δ) (a : confined L u) (b : confined L v) :
    ‖u-v‖ ≤ Species.μ.real (allSlots L)*δ := by
  let Z := allSlots L
  have s : MeasurableSet Z := MeasurableSet.univ.prod measurableSet_closedBall
  have m : Species.μ Z ≠ ⊤ := (isCompact_univ.prod (isCompact_closedBall _ _)).measure_lt_top.ne
  have i : Integrable (Z.indicator (fun _ => δ)) Species.μ :=
    (integrableOn_const m).integrable_indicator s
  rw [L1.norm_eq_integral_norm]
  refine (integral_mono_ae (L1.integrable_coeFn (u-v)).norm i ?_).trans_eq ?_
  · filter_upwards [p,a,b,Lp.coeFn_sub u v] with y h j d e
    rw [e,Pi.sub_apply,Real.norm_eq_abs]
    by_cases k : y ∈ Z
    · rw [indicator_of_mem k]
      exact h
    have w : y.2 ∉ closedBall (0:Space) L := fun t => k ⟨mem_univ _,t⟩
    rw [j w,d w,indicator_of_notMem k,sub_zero,abs_zero]
  rw [integral_indicator s,setIntegral_const,smul_eq_mul]

theorem Close.feeds (p : Close u v δ) (P : Parameters) (i : Fin 6) :
    ∀ᵐ x ∂cap, |feed P u i x-feed P v i x| ≤ δ := by
  apply ae_restrict_of_ae
  filter_upwards [species_ae p i,species_ae (clip_ae P.A u) i,species_ae (clip_ae P.A v) i]
    with x h j d
  rw [feed,feed,j,d,Function.comp_apply,Function.comp_apply]
  simpa only [Real.norm_eq_abs,NNReal.coe_one,one_mul] using
    ((bound_lip P.A).norm_sub_le (u (i,x)) (v (i,x))).trans (by simpa using h)

theorem Close.pair (p : Close u v δ) (P : Parameters) :
    ∀ᵐ z ∂cap.prod cap,
      |pairDensity (scaledRate P.c P.q) (feed P u 0) (feed P u 1) z -
       pairDensity (scaledRate P.c P.q) (feed P v 0) (feed P v 1) z| ≤
        P.K*(2*P.A)*δ := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (p.feeds P 0),
    Measure.quasiMeasurePreserving_snd.ae (p.feeds P 1),
    Measure.quasiMeasurePreserving_fst.ae (feed_box P v 0),
    Measure.quasiMeasurePreserving_snd.ae (feed_box P u 1)] with z a b j d
  have k : |scaledRate P.c P.q z| ≤ P.K := (scaledRate_bound P.hc P.q).bound z
  simp only [pairDensity,← mul_sub,abs_mul]
  rw [mul_assoc P.K]
  refine mul_le_mul k ?_ (abs_nonneg _) P.nonneg.1
  rw [show feed P u 0 z.1 * feed P u 1 z.2 - feed P v 0 z.1 * feed P v 1 z.2 =
    (feed P u 0 z.1-feed P v 0 z.1)*feed P u 1 z.2 +
    feed P v 0 z.1*(feed P u 1 z.2-feed P v 1 z.2) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg j.1,abs_of_nonneg d.1]
  linarith only [mul_le_mul a d.2 d.1 ((abs_nonneg _).trans a),mul_le_mul j.2 b
    (abs_nonneg _) P.hA]

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
