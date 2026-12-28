/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialLinked

/-! # Localized field and velocity contributions for momentum tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
open Fields MeasureTheory Set Filter Topology Metric Column Sample FieldData
open GraphMetric GraphMetric.Cuts GraphMetric.Cuts.PhaseMoment Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime V)
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Linked

variable {u : Slot} {i : Fin 6} {W : Set Space} {b : Calibrated} {P : Parameters}
    {m q : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ} {L t : ℝ}
    {g : Fin 6 → Spacetime → Space → ℝ} {U : MaxwellGroup.State} {H : Space → Space}
    {J : ℝ → MaxwellGroup.State} {w : ℝ → Space → Cell}
    (e : Linked u i W b P m q rate L g U H J w) {a h : Space → ℝ}

include e

theorem flow (ht : t ∈ Icc (0:ℝ) 10) (ca : ContDiff ℝ ∞ a)
    (ka : HasCompactSupport a) (wa : tsupport a ⊆ W) (ch : ContDiff ℝ ∞ h) :
    streamField m q t L g (select u.R i a h) (fun t => ⇑(forced U (fun s => -J s) t)) H =
      (∫ s in (0:ℝ)..t, ∫ x, pair u.R (u.advect h) (scalar a) (s,x)) +
       ∫ s in (0:ℝ)..t, ∫ x, pair u.R (Cuts.transport u.f u.V h) (fderiv ℝ a) (s,x) := by
  have ca' : Continuous (scalar a) := ca.continuous.smul continuous_const
  have ka' : HasCompactSupport (scalar a) := ka.smul_right
  have d := ca.continuous_fderiv (by simp)
  rw [streamField,← intervalIntegral.integral_add (pair_time (u.drift ch) ca' ka' ht)
    (pair_time (u.flows ch) d (ka.fderiv ℝ) ht),
    intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2)
    (Measure.ae_ae_of_ae_prod e.phase), ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) e.field] with s hs hst f
  rw [← integral_add (pair_int (u.drift ch) ca' ka' s).1 (pair_int (u.flows ch) d
    (ka.fderiv ℝ) s).1]
  apply integral_congr_ae
  filter_upwards [hs,f] with x hx fx
  have l := e.density s x
  rw [show w s x = Transport.stateAt L g s x from hx] at l
  by_cases xw : x ∈ W
  · exact u.stream_one (X := (forced U (fun s => -J s) s x,H x))
      ⟨hst.1.le,hst.2.trans ht.2⟩ ca ch l e.velocity (fx xw)
  have xw' := mt (@wa x) xw
  have zero (j : Fin 6) (p : Space) : fderiv ℝ (select u.R i a h j) (s,x,p) = 0 := by
    have h₀ : select u.R i a h j =ᶠ[𝓝 (s,x,p)] fun _ => 0 := by
      filter_upwards [((continuousAt_snd (p := (s,x,p))).fst).preimage_mem_nhds
        ((isClosed_tsupport a).isOpen_compl.mem_nhds xw')] with z hz
      simp [select,image_eq_zero_of_notMem_tsupport (x := z.2.1) hz]
    rw [h₀.fderiv_eq]
    simp
  have za : fderiv ℝ a x = 0 := image_eq_zero_of_notMem_tsupport (fun hx => xw' (tsupport_fderiv_subset ℝ hx))
  simp [integralTest,Transport.streaming,zero,pair,scalar,image_eq_zero_of_notMem_tsupport xw',
    za]

end Linked

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
