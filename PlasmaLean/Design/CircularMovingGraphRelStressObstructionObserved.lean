/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionField

/-! # The all-species field bound on every certified run -/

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

/-- The deuterium channel alone controls the field in every measurement
region. This recovers a normalized field representative even for a run
whose measurements were supplied without an explicit field ceiling. -/
theorem observed (mh : Measurable H) (he : 0 < ε) :
    ∃ Z, Nonempty (Observed (Dilation.back (SI.light*Λ) ⁻¹' W) (r.run.run 0).u₀
      (H ∘ Dilation.back Λ) r.run.J Z) := by
  let u := r.system.u 0
  obtain ⟨Z,pz,b⟩ := field_bound (masses_pos 0) (charge_pos he) u.pos u.nonneg
  have h : Measurable (H ∘ Dilation.back Λ) := mh.comp
    (show Measurable (Dilation.back Λ) by unfold Dilation.back; fun_prop)
  suffices w : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10),
      Observed.Bound (Dilation.back (SI.light*Λ) ⁻¹' W) (H ∘ Dilation.back Λ) Z
        (forced (r.run.run 0).u₀ (fun s => -r.run.J s) t) by
    obtain ⟨d,_⟩ := Observed.of_bound h pz r.run.whole.continuous w
    exact ⟨Z,⟨d⟩⟩
  have m := Measure.quasiMeasurePreserving_smul (volume : Measure Space) light_pos.ne'
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  filter_upwards [m.ae (r.certified.fields t (Ioc_subset_Icc_self ht))] with z hz hz'
  obtain ⟨ef,bf⟩ := hz hz'
  rw [← CompleteRun.scale_back,Spatial.back,inv_smul_smul₀ light_pos.ne'] at bf
  rw [Spatial.back,inv_smul_smul₀ light_pos.ne'] at ef
  apply b
  filter_upwards [(r.system.u 0).bd t (SI.light • z)] with p hp
  have a := hp.2.2
  rw [r.system.acceleration,ef,bf,Spatial.acceleration] at a
  exact a

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
