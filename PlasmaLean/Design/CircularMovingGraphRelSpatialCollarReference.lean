/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialCollarSubtract

/-! # Uniform field control of a comparison run up to the closed endpoint -/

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
open MaxwellGroup Column

namespace CollarEnergy

/-- The pointwise ceiling passes through the endpoint by strong continuity
in the Maxwell energy space. No pointwise continuity in time is assumed. -/
theorem extend_wave {f : ℝ → MaxwellGroup.State} (hf : Continuous f) {B : ℝ}
    (h : ∀ t ∈ Ico (0:ℝ) 10, ∀ᵐ z ∂volume, ‖f t z‖ ≤ B)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) : ∀ᵐ z ∂volume, ‖f t z‖ ≤ B := by
  rw [← closure_Ico (by norm_num : (0:ℝ) ≠ 10)] at ht
  obtain ⟨v,k,m⟩ := mem_closure_iff_seq_limit.mp ht
  obtain ⟨n,_,w⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((hf.tendsto t).comp m)).exists_seq_tendsto_ae
  filter_upwards [w,ae_all_iff.mpr (fun j => h (v (n j)) (k _))] with z hz ez
  exact le_of_tendsto hz.norm (Eventually.of_forall ez)

variable {τ b c ε : ℝ} (d : Device τ b) (x : Zone d.a c 1) (y : Zone d.a c 0.9)
    (P : Parameters) (P₀ R N : ℝ) {Q L : ℝ} {α : Fin 6 → ℝ}

theorem field_cap (ε : ℝ) (ql : Q < L) (pos : ∀ i, 0 ≤ α i) :
    ∃ B, 0 ≤ B ∧ ∀ᶠ Λ : ℝ in atTop, ∀ {s : Sensors} {C : ℝ}
      (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ),
        ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ z ∂volume, ‖wave r t z‖ ≤ B := by
  obtain ⟨_,b⟩ := d.cap
  have meas (i) : Measurable (fun z : ℝ => α i/z^3) := by fun_prop
  obtain ⟨_,_,sg⟩ := SheetRun.cube_rates pos (show (fun i z => α i/z^3) = _ from rfl) L
  obtain ⟨B,_,pb,_,_,k⟩ := StoppedRun.lifetime (rate:=fun i z => α i/z^3) b d.wall
    (by norm_num : (0:ℝ) < 10) ql meas sg P N (chargeUnit ε)
  refine ⟨B,pb,?_⟩
  filter_upwards [k] with Λ z s C r
  refine extend_wave r.run.law.continuous ?_
  intro t ht
  apply r.run.pass_bound ht
  intro n v hv u
  let a := r.run
  have h := Pulse.Discrepancy.observe_pair (a.k n) (a.run n).pos.le
    (prefixHistory (a.run n).le (a.run n).u) (a.run n).D
    (a.run n).pulse.evolution.field.real (b.background (a.unit n) (a.run n).background) v u
  exact (norm_fst_le _).trans (h.trans ((z (a.unit n) (a.pos n) (a.run n)).2 v hv))

end CollarEnergy
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
