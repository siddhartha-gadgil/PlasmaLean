/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptCoil

/-! # Signed magnetic energy change measured inside the physical vessel -/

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

open RelBackground

include wall in
theorem signed_magnetic (he : 0 < ε) (pl : 0 < Λ) (h : MemLp (H ∘ Dilation.back Λ) 2 volume)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10)
    (sub : cthickening t (Dilation.back Λ ⁻¹' closure (core v.S v.w)) ⊆ Dilation.back Λ ⁻¹' W) :
    let T := (r.run.run 0).u₀
    let Y := forced T (fun s => -r.run.J s) t
    let D := Dilation.back (SI.light*Λ) ⁻¹' W
    (∫ z in D, ‖r.system.B t z‖^2 - ‖r.system.B 0 z‖^2) / permeability ε =
      Distributed.jouleUnit * ((‖Y + coilState h‖^2 - ‖T + coilState h‖^2) -
        ‖Prompt.electric Y‖^2) := by
  classical
  intro T Y D
  have md : MeasurableSet D := wall.wall.op.measurableSet.preimage
    (show Measurable (Dilation.back (SI.light*Λ)) by unfold Dilation.back; fun_prop)
  let F := fun z => ‖readB (Y z) + H (Dilation.back Λ z)‖^2 -
    ‖readB (T z) + H (Dilation.back Λ z)‖^2
  have k : (∫ z, F (Spatial.back z)) = SI.light^3 * (∫ z, F z) := by
    unfold Spatial.back
    rw [Measure.integral_comp_inv_smul_of_nonneg volume F light_pos.le,smul_eq_mul]
    simp [Space]
  have m : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
  have j : (∫ z in D, ‖r.system.B t z‖^2 - ‖r.system.B 0 z‖^2) =
      magneticUnit ε ^ 2 * (∫ z, F (Spatial.back z)) := by
    rw [← integral_indicator md,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [m.ae (r.run.exterior_wave wall pl ht),r.certified.fields t ht,
      r.certified.fields 0 (by constructor <;> norm_num)] with z w f g
    by_cases hz : z ∈ D
    · specialize f hz
      specialize g hz
      dsimp only at f g
      rw [MaxwellGroup.initial] at g
      rw [indicator_of_mem hz,f.2,g.2,norm_smul,norm_smul,mul_pow,mul_pow,
        Real.norm_eq_abs,sq_abs,← mul_sub,← CompleteRun.scale_back]
    have e : Spatial.back z ∉ cthickening t (Dilation.back Λ ⁻¹' closure (core v.S v.w)) := by
      intro i
      apply hz
      change Dilation.back (SI.light*Λ) z ∈ W
      rw [← CompleteRun.scale_back]
      exact sub i
    have eq : Y (Spatial.back z) = T (Spatial.back z) := w e
    dsimp only [F]
    rw [indicator_of_notMem hz,eq,sub_self,mul_zero]
  have pos : 0 < permeability ε := by have := light_pos; unfold permeability; positivity
  have t₀ := (r.run.run 0).nominal
  rw [j,k,← mul_assoc,(Distributed.field_units he).2,mul_assoc,mul_div_cancel_left₀ _ pos.ne',
    ← Prompt.magnetic_change t₀.1.2.1 (r.orbit_real ht) (Prompt.magnetic_parity t₀.2.2.1) h]
  rfl


end MeteredRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
