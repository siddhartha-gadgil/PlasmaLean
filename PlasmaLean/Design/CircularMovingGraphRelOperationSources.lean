/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOperationSI
public import PlasmaLean.Design.CircularMovingGraphRelEveryData

/-! # SI thermal source identities from the physical six-population law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation

open Fields MeasureTheory Set Filter Topology Metric
open Flight Flight.Species Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic GraphMetric.Cuts
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

open PlasmaLean.Contract

/-- The only analytic data needed for bounded reaction readings. -/
structure Cells (P : Parameters) (M L : ℝ) (u : ℝ → Space → Cell) : Prop where
  meas : StronglyMeasurable (Function.uncurry u)
  packed : ∀ t x, Packed P M L (u t x)

variable {M L : ℝ} {P : Parameters} {u : ℝ → Space → Cell} {b : Calibrated}
  {W : Set Space} {s : SI.System W}

theorem cells_of_traces {m q : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ} {S R : ℝ}
    {g : Fin 6 → Average.Spacetime → Space → ℝ} {x₀ : Total}
    {U : MaxwellGroup.State} {H : Space → Space} {J : ℝ → MaxwellGroup.State}
    (p : 0 ≤ M) (h : Every.Traces b P m q rate S L R M g x₀ U H J u) :
    Cells P M L u :=
  ⟨h.meas,fun t x => ⟨p,h.box t x,h.fuel t x,h.support t x⟩⟩

theorem Cells.si (a : Cells P M L u) : Cells P M L (restore u) := by
  have e : Measurable (fun z : ℝ × Space => (z.1,SI.light⁻¹ • z.2)) := by fun_prop
  exact ⟨a.meas.comp_measurable e,fun t x => a.packed t (SI.light⁻¹ • x)⟩

theorem Cells.nonneg (a : Cells P M L u) : 0 ≤ M := (a.packed 0 0).nonneg

theorem Meter.bounded {f : Cell → ℝ} {B : ℝ} (m : Meter P M L B f)
    (a : Cells P M L u) (k : ℝ) :
    SI.BoundedField (fun t x => k * f (u t x)) := by
  obtain ⟨F,c,j⟩ := m.extension
  have e : (fun z : ℝ × Space => F (u z.1 z.2)) = fun z => f (u z.1 z.2) :=
    funext (fun z => j _ (a.packed z.1 z.2))
  have q : Measurable (fun z : ℝ × Space => F (u z.1 z.2)) :=
    (c.comp_stronglyMeasurable a.meas).measurable
  rw [e] at q
  refine ⟨measurable_const.mul q,‖k‖ * B,fun t _ x => ?_⟩
  obtain ⟨p,h⟩ := m.bound _ (a.packed t x)
  rw [norm_mul,Real.norm_of_nonneg p]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem Meter.power_bound {f : Cell → ℝ} {B : ℝ} (m : Meter P M L B f)
    (a : Cells P M L u) : SI.BoundedField (power f u) :=
  m.bounded a.si _

theorem moments (d : Spatial.Thermal s b P u) (a : Cells P M L u) :
    s.Moments (powers b P u) := by
  constructor
  · intro i
    funext t x
    rw [source d]
    obtain ⟨m,n,g,_⟩ := counts b (a.si.packed t x)
    have q : Fusion.fusionEnergy ≠ 0 := by norm_num [Fusion.fusionEnergy,Fusion.keV]
    have eq (y : ℝ) : (10^20 * Fusion.fusionEnergy * y) / Fusion.fusionEnergy = 10^20*y := by
      field_simp
    cases i
    · change 10^20 * (∫ p, rawLaw b P (restore u t x) (0,p)) =
        -(10^20 * Fusion.fusionEnergy * events b P (restore u t x) / Fusion.fusionEnergy)
      rw [m,eq,mul_neg]
    · change 10^20 * (∫ p, rawLaw b P (restore u t x) (1,p)) =
        -(10^20 * Fusion.fusionEnergy * events b P (restore u t x) / Fusion.fusionEnergy)
      rw [n,eq,mul_neg]
    change 10^20 * (∫ p, rawLaw b P (restore u t x) (2,p)) = -(0:ℝ)
    rw [g,mul_zero,neg_zero]
  funext t x
  simp only [Finset.sum_apply,born d,← Finset.mul_sum,thermal_kinetic b (a.si.packed t x)]
  simp only [powers,power,Pi.sub_apply,Pi.add_apply]
  ring

theorem sources (d : Spatial.Thermal s b P u) (a : Cells P M L u) :
    s.Sources (powers b P u) := by
  have v := a.nonneg
  refine ⟨moments d a,(events_meter b v).bounded a.si _,
    (deposit_meter b v).power_bound a,(radiation_meter b v).power_bound a,
    ((loss_meter b v).power_bound a).add ((extracted_meter b v).power_bound a),?_⟩
  intro t _ x
  have y := a.si.packed t x
  have c : (0:ℝ) ≤ 10^20 * Fusion.keV := by norm_num [Fusion.keV]
  exact ⟨mul_nonneg (by norm_num [Fusion.fusionEnergy,Fusion.keV]) (event_bound b y).1,
    mul_nonneg c ((deposit_meter b v).bound _ y).1,
    mul_nonneg c ((radiation_meter b v).bound _ y).1⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation
