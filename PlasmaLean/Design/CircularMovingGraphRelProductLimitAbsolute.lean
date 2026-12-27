/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitForce

/-! # Absolute convergence of the angular and control terms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Sample

variable {S C L : ℝ} {T : ℕ → ℝ} {c : ℕ → Space} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {f : ℕ → ℝ → Total} {s : Sensors} {P : Parameters} {K : Set Spacetime}
    {ψ : Spacetime → Species.Momentum → ℝ}
    {φ : Weight} {A : ℝ}

variable {rate : Fin 6 → ℝ → ℝ}

/-- The angular term of the limiting weak equation has an integrable
momentum integrand for each species, even with an inverse-cube rate.
The resulting sum is integrable in space-time. -/
theorem angular_integrable (w : Sample T f S L C c s P F z g)
    (ha : A ≤ S) (h : Test φ) (d : ∀ i, ContDiff ℝ 2 (φ i))
    (hr : ∀ i, Measurable (rate i)) (sing : Singular L rate) :
    (∀ᵐ x ∂volume.restrict (region A φ), ∀ i,
      Integrable (fun v => cellsOf L g x (i,v) *
        (rate i ‖v‖ * AngleTest.lap (fun p => cellTest φ x (i,p)) v))) ∧
      IntegrableOn (fun x => cellLap φ rate x (cellsOf L g x)) (region A φ) := by
  have dh : Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => show 0 < (1:ℝ)/(n+1) by positivity⟩
  have e := (w.shorten ha).regional.subset (region_bounds h A).2.2
  refine ⟨?_,(jump_strong h d hr sing dh (fun _ => by positivity) e).limit⟩
  filter_upwards [e.cells] with x b i
  have u := (AngleTest.integrable (cslot (slice_smooth d i) x) (sing i).choose_spec).1
  have j := Integrable.bdd_mul u (slot_meas _ i).restrict
    (ae_restrict_of_ae (slot_box b.limit i))
  apply IntegrableOn.integrable_of_ae_notMem_eq_zero j
  filter_upwards [species_ae b.limit.support i] with y l f
  rw [l (fun a => f (closedBall_subset_ball (lt_add_one L) a)),zero_mul]

/-- All collision and control momentum pairings are ordinary L¹ integrals,
including beyond the momentum cutoff used in the controller. -/
theorem law_slot_integrable (w : Sample T f S L C c s P F z g)
    (b : Calibrated) (ha : A ≤ S) (h : Test φ) :
    ∀ᵐ x ∂volume.restrict (region A φ),
      Integrable (fun y => s.law b P (cellsOf L g x) y * cellTest φ x y) Species.μ := by
  have e := (w.shorten ha).regional.subset (region_bounds h A).2.2
  filter_upwards [e.states.2] with x v
  exact (v.law b 0 ((laboratory h volume).slot x)).1

/-- Actual initial test integrals are finite for every fixed L¹ launch. -/
theorem initial_l1 (h : Test φ) (u : Total) (a : Space) :
    Integrable (fun y => u (GraphMetric.PlanarCap.shifted a y) * eval φ 0 y) Species.ν := by
  obtain ⟨C,d⟩ := h.bound
  have k := (Lp.memLp u).comp_measurePreserving (GraphMetric.PlanarCap.shift_mp a)
  apply (memLp_one_iff_integrable.mp k).mul_bdd (h.eval_cont 0).aestronglyMeasurable (c := C)
  filter_upwards with y
  simpa only [Complex.norm_real] using d 0 y

end Sample

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
