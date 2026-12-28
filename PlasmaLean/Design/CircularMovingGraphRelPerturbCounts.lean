/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPerturbPhysics
public import PlasmaLean.Design.CircularMovingGraphRelOperationSI
public import PlasmaLean.Design.CircularMovingGraphRelSpatialUnits
public import PlasmaLean.Design.CircularMovingGraphCutSISources

/-! # Exact SI launch counts after angular perturbations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
open Fields Set Filter Topology Metric MeasureTheory
open Bath.Burn.Rel Flight Flight.Species Mild

open Kernel.Local.Reaction PlanarCap Transfer Pulse
open Bath.Burn Bath.Burn.Retain Cuts

variable {D I O W : Set Space} {δ Λ : ℝ} {α : Kernel.Preparation} {κ : ℝ}
    {X : Kernel.Zone α κ 1} {Y : Kernel.Zone α κ 0.9}
    {w : Total} {u : ℝ → Space → Cell} {s : SI.System W}
    {r : Calibrated} {P : Parameters} (a : Profile D δ)

/-- All six counts at the trace of the perturbed launch equal those
of the unmodified phase datum. No angular agreement is needed. -/
theorem Profile.trace_counts (d : δ ≤ 1) (h : Agrees X Y I O 1 Λ w)
    (init : ∀ᵐ z, u 0 z = atPoint (a.modulate d w) z) :
    ∀ᵐ z, ∀ i : Fin 6, rawCount (u 0 z) i = ∫ p, w (z,i,p) := by
  filter_upwards [init,RelFiber.curry_ae ENNReal.one_ne_top (a.modulate d w),
    Measure.ae_ae_of_ae_prod (a.rep d h),Measure.ae_ae_of_ae_prod (datum_ae h)]
    with z e j k m i
  rw [e,rawCount]
  exact (integral_congr_ae (species_ae (EventuallyEq.trans j k) i)).trans
    (((a.moments X Y _ _).total z i).trans (integral_congr_ae (species_ae m i)).symm)

theorem packet_share {N : ℝ} (Z : Kernel.Zone α κ N) (i : Contract.PulseSpecies) :
    (∫ p, distribution Z N ((position i).castSucc.castSucc,p)) = N*launchShare i := by
  have h := dist_eval Z N (position i).castSucc.castSucc (fun _ => 1) measurable_const
  rw [integral_const,smul_eq_mul,mul_one,congrFun (initial_counts Z) _] at h
  simp only [mul_one] at h
  cases i <;> exact h

/-- Any spatial trajectory with the correct launch counts gives the
SI launch laws on every measurement set. The cells can be anisotropic. -/
theorem si_launch_of_counts (h : Agrees X Y I O 1 Λ w)
    (m : ∀ᵐ z, ∀ i : Fin 6, rawCount (u 0 z) i = ∫ p, w (z,i,p))
    (th : Spatial.Thermal s r P u) (E : Set Space) :
    s.Launch (Dilation.back SI.light ⁻¹' (Dilation.back Λ ⁻¹' I))
      (Dilation.back SI.light ⁻¹' (Dilation.back Λ ⁻¹' O)) E := by
  classical
  intro i
  have q : QuasiMeasurePreserving (Dilation.back SI.light) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero Spatial.light_pos.ne')
  apply ae_restrict_of_ae
  filter_upwards [q.ae m,q.ae (Measure.ae_ae_of_ae_prod h)] with z hm hh
  let x := Dilation.back SI.light z
  let j := (position i).castSucc.castSucc
  have b := species_ae hh j
  rw [Operation.number th]
  change 10^20 * rawCount (u 0 x) j = _
  rw [hm]
  by_cases o : Dilation.back Λ x ∈ O
  · rw [indicator_of_mem (show z ∈ Dilation.back SI.light ⁻¹' (Dilation.back Λ ⁻¹' O) from o),
      nominal]
    by_cases l : Dilation.back Λ x ∈ I
    · rw [piecewise_eq_of_mem _ _ _ (show z ∈ Dilation.back SI.light ⁻¹'
        (Dilation.back Λ ⁻¹' I) from l),integral_congr_ae (b.mono fun _ a => a.1 l),
        packet_share X i,one_mul]
    rw [piecewise_eq_of_notMem _ _ _ (show z ∉ Dilation.back SI.light ⁻¹'
      (Dilation.back Λ ⁻¹' I) from l),integral_congr_ae (b.mono fun _ a => a.2.1 ⟨o,l⟩),
      one_mul,packet_share Y i]
    ring
  rw [indicator_of_notMem (show z ∉ Dilation.back SI.light ⁻¹' (Dilation.back Λ ⁻¹' O) from o),
    integral_eq_zero_of_ae (b.mono fun _ a => a.2.2 o),mul_zero]

theorem Profile.si_launch (d : δ ≤ 1) (h : Agrees X Y I O 1 Λ w)
    (init : ∀ᵐ z, u 0 z = atPoint (a.modulate d w) z)
    (th : Spatial.Thermal s r P u) (E : Set Space) :
    s.Launch (Dilation.back SI.light ⁻¹' (Dilation.back Λ ⁻¹' I))
      (Dilation.back SI.light ⁻¹' (Dilation.back Λ ⁻¹' O)) E :=
  si_launch_of_counts h (a.trace_counts d h init) th E

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
