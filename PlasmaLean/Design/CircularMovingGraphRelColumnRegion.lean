/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKinetic
public import PlasmaLean.Design.CircularMovingGraphRelColumnTensor
public import PlasmaLean.Design.CircularMovingGraphRelColumnStopped

/-! # Momentum observations on a finite spacetime cylinder -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction
open Mild.Pulse (Sample Weight Test)
open Pulse.Transport
open Average (Spacetime)

variable {S C L A b : ℝ} {τ : ℕ → ℝ} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {f : ℕ → ℝ → Total} {s : Sensors} {P : Parameters}
    {D H : ℕ → Field} {X Y : ℝ × Space → Space} {ι : ℕ → ℕ}
    {m q : Fin 6 → ℝ} {φ : Weight}

def tube (A b : ℝ) : Measure (ℝ × Space) :=
  (volume.restrict (Ioc 0 A)).prod (volume.restrict (ball (0:Space) b))

instance tube_finite (A b : ℝ) : IsFiniteMeasure (tube A b) := by
  have : IsFiniteMeasure (volume.restrict (ball (0:Space) b)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  unfold tube
  infer_instance

theorem tube_restrict (A b : ℝ) :
    tube A b = (strip A).restrict (Prod.snd ⁻¹' ball (0:Space) b) := by
  have e := Measure.prod_restrict (μ := volume.restrict (Ioc (0:ℝ) A))
    (ν := volume) univ (ball (0:Space) b)
  rw [Measure.restrict_univ,univ_prod] at e
  exact e

theorem tube_region (w : Sample τ f S L C (fun _ => 0) s P F z g)
    (ha : A < S) (b : ℝ) :
    RegionalLimit (tube A b) P s L (fun n x => lab τ L F (fun _ => 0) z n x.1 x.2)
      (fun x => stateAt L g x.1 x.2) := by
  have k : MeasurableSet (Pulse.slab S) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst _ _ _).measurable
  have p := ((WithLp.volume_preserving_toLp ℝ Space).restrict_preimage k).quasiMeasurePreserving
  have h : tube A b ≤ volume.restrict ((WithLp.toLp 2) ⁻¹' Pulse.slab S) := by
    rw [tube,Measure.prod_restrict,← Measure.volume_eq_prod]
    apply Measure.restrict_mono _ le_rfl
    exact fun _ hx => ⟨hx.1.1,hx.1.2.trans_lt ha⟩
  exact ⟨fun n => ((w.regional.seq n).comp_quasiMeasurePreserving p).mono_measure h,
    (w.regional.limit.comp_quasiMeasurePreserving p).mono_measure h,
    ae_mono h (p.ae w.regional.cells)⟩

theorem values_norm (x y : Space) : ‖values x y‖ = max ‖x‖ ‖y‖ := by
  rw [values,Prod.norm_def,Species.electric_norm]

theorem values_cont : Continuous (fun z : Space × Space => values z.1 z.2) :=
  (Species.electric_cont.comp continuous_fst).prodMk continuous_snd

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
