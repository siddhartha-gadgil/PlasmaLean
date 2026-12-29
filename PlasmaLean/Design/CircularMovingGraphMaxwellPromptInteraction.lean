/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptTransfer

/-! # The observed magnetic field belongs to the vessel energy space -/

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

include wall in
theorem magnetic_energy {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) :
    MemLp (r.system.B t) 2 (volume.restrict (Dilation.back (SI.light*Λ) ⁻¹' W)) := by
  obtain ⟨h,_⟩ := r.coil_cancels
  let V := forced (r.run.run 0).u₀ (fun s => -r.run.J s) t
  let F := fun x => readB (V x) + H (Dilation.back Λ x)
  have m : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
  have p : MemLp F 2 volume := (readB.comp_memLp V).add h
  have k : MemLp (fun z => F (Spatial.back z)) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm (p.aestronglyMeasurable.comp_quasiMeasurePreserving m)).mpr
    exact (Prompt.magnetic_sq_int V h).comp_smul (inv_ne_zero light_pos.ne')
  have md := wall.wall.op.measurableSet.preimage
    (show Measurable (Dilation.back (SI.light*Λ)) by unfold Dilation.back; fun_prop)
  apply ((k.const_smul (magneticUnit ε)).restrict _).ae_eq
  filter_upwards [ae_restrict_mem md,ae_restrict_of_ae (r.certified.fields t ht)] with z hz f
  specialize f hz
  rw [f.2,← CompleteRun.scale_back]
  rfl

include wall in
theorem magnetic_cross {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) :
    let D := Dilation.back (SI.light*Λ) ⁻¹' W
    (∫ z in D, ⟪r.system.B 0 z,r.system.B t z - r.system.B 0 z⟫) =
      ((∫ z in D, ‖r.system.B t z‖^2 - ‖r.system.B 0 z‖^2) -
       (∫ z in D, ‖r.system.B t z - r.system.B 0 z‖^2))/2 := by
  intro D
  have u := r.magnetic_energy wall ht
  have v := r.magnetic_energy wall (t:=0) (by constructor <;> norm_num)
  have i {Y : Space → Space} (p : MemLp Y 2 (volume.restrict D)) :=
    (memLp_two_iff_integrable_sq_norm p.aestronglyMeasurable).mp p
  erw [← integral_sub ((i u).sub (i v)) (i (u.sub v)),← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pi.sub_apply,inner_sub_right,real_inner_self_eq_norm_sq,
    norm_sub_sq_real,real_inner_comm (r.system.B t z)]
  ring


end MeteredRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
