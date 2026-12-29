/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptInterior

/-! # Restoring the dimensional factors for each energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

open MaxwellGroup Column
open scoped RealInnerProductSpace
namespace MeteredRun

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)

private theorem restore_norm {D : Set Space} (m : MeasurableSet D)
    {Y F : Space → Space} {a : ℝ}
    (e : ∀ᵐ z ∂volume, D.indicator F z = a • Y (Spatial.back z)) :
    (∫ z in D, ‖F z‖ ^ 2) = a^2 * SI.light^3 * (∫ z, ‖Y z‖ ^ 2) := by
  have k : (∫ z, ‖Y (Spatial.back z)‖ ^ 2) = SI.light^3 * (∫ z, ‖Y z‖ ^ 2) := by
    unfold Spatial.back
    rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun z => ‖Y z‖ ^ 2) light_pos.le,
      smul_eq_mul]
    simp [Space]
  rw [mul_assoc,← k,← integral_const_mul,← integral_indicator m]
  apply integral_congr_ae
  filter_upwards [e] with z g
  have q : D.indicator (fun z => ‖F z‖ ^ 2) z = ‖D.indicator F z‖ ^ 2 := by
    by_cases h : z ∈ D <;> simp [h]
  rw [q,g,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

include wall in
theorem energy_pair (he : 0 < ε) (pl : 0 < Λ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10)
    (sub : cthickening t (Dilation.back Λ ⁻¹' closure (core v.S v.w)) ⊆ Dilation.back Λ ⁻¹' W) :
    let T := (r.run.run 0).u₀
    let Y := forced T (fun s => -r.run.J s) t
    let D := Dilation.back (SI.light*Λ) ⁻¹' W
    ε * (∫ z in D, ‖r.system.E t z‖ ^ 2) =
        Distributed.jouleUnit * ‖Prompt.electric Y‖ ^ 2 ∧
      (∫ z in D, ‖r.system.B t z - r.system.B 0 z‖ ^ 2) / permeability ε =
        Distributed.jouleUnit * ‖Prompt.induction Y - Prompt.induction T‖ ^ 2 := by
  intro T Y D
  have md : MeasurableSet D := wall.wall.op.measurableSet.preimage
    (show Measurable (Dilation.back (SI.light*Λ)) by unfold Dilation.back; fun_prop)
  have p : RealState Y := r.orbit_real ht
  have q : RealState T := (r.run.run 0).nominal.1.2.1
  have s : RealState (Y-T) := by
    rw [real_iff,map_sub,(real_iff _).mp p,(real_iff _).mp q]
  have k := r.read_difference wall pl ht sub
  have u := Distributed.field_units he
  constructor
  · have e := restore_norm md (Y:=fun x => readE (Y x)) (k.mono fun _ h => h.1)
    rw [e,Prompt.electric_integral p,← mul_assoc,← mul_assoc,u.1]
  have e := restore_norm md (Y:=fun x => readB ((Y-T) x)) (k.mono fun _ h => h.2)
  have pos : 0 < permeability ε := by have := light_pos; unfold permeability; positivity
  rw [e,← Prompt.induction_diff,Prompt.induction_integral s,u.2,
    mul_assoc,mul_div_cancel_left₀ _ pos.ne']


end MeteredRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
