/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterReleaseTube

/-! # Uniform-in-time SI field control for the actual released pulse -/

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
namespace MeteredRun

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pl : 0 < Λ)

variable {B bad : Set Space} {M K₁ : ℝ}
    (d : Observed (Dilation.back (SI.light*Λ) ⁻¹' W) (r.run.run 0).u₀
      (H ∘ Dilation.back Λ) r.run.J K₁)

include wall in
theorem read_fields (hd : d.Every) {t : ℝ} (ht : t ∈ Icc 0 10) :
    ∀ᵐ z ∂volume.restrict (Dilation.back (SI.light*Λ) ⁻¹' W),
      r.system.E t z = electricUnit ε • d.E t (Spatial.back z) ∧
      r.system.B t z = magneticUnit ε • d.B t (Spatial.back z) := by
  have m : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
  have md := wall.wall.op.measurableSet.preimage (show Measurable (Dilation.back (SI.light*Λ))
    by unfold Dilation.back; fun_prop)
  filter_upwards [ae_restrict_mem md,ae_restrict_of_ae (r.certified.fields t ht),
    ae_restrict_of_ae (m.ae (hd t ht))] with z hz f g
  specialize f hz
  have a : Spatial.back z ∈ meterSet (Dilation.back (SI.light*Λ) ⁻¹' W) := by
    change SI.light • SI.light⁻¹ • z ∈ Dilation.back (SI.light*Λ) ⁻¹' W
    rwa [smul_inv_smul₀ light_pos.ne']
  specialize g a
  dsimp only [Function.comp_apply] at f g
  rw [g.1,g.2,CompleteRun.scale_back]
  exact f

include wall in
theorem field_caps (hd : d.Every) {t : ℝ} (ht : t ∈ Icc 0 10) :
    let m := volume.restrict (Dilation.back (SI.light*Λ) ⁻¹' W)
    AEStronglyMeasurable (r.system.E t) m ∧ AEStronglyMeasurable (r.system.B t) m ∧
    (∀ᵐ z ∂m, ‖r.system.E t z‖ ≤ ‖electricUnit ε‖ * K₁) ∧
    (∀ᵐ z ∂m, ‖r.system.B t z‖ ≤ ‖magneticUnit ε‖ * K₁) := by
  intro m
  have a := r.read_fields wall d hd ht
  have b : Measurable (fun z => (t,Spatial.back z)) := by unfold Spatial.back; fun_prop
  exact ⟨((d.measE.comp b).const_smul (electricUnit ε)).aestronglyMeasurable.congr
    (a.mono fun _ h => h.1.symm),
    ((d.measB.comp b).const_smul (magneticUnit ε)).aestronglyMeasurable.congr
      (a.mono fun _ h => h.2.symm),
    a.mono fun z h => by
      rw [h.1,norm_smul]
      exact mul_le_mul_of_nonneg_left (d.bound t _).1 (norm_nonneg _),
    a.mono fun z h => by
      rw [h.2,norm_smul]
      exact mul_le_mul_of_nonneg_left (d.bound t _).2 (norm_nonneg _)⟩

/-- The norm is strong L² in space, uniform over the closed time interval.
The denominator is the cube of the physical length scale. -/
def FieldBound (E₀ B₀ : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 10,
    SquareBound (Dilation.back (SI.light*Λ) ⁻¹' W) (SI.light*Λ) E₀ (r.system.E t) ∧
    SquareBound (Dilation.back (SI.light*Λ) ⁻¹' W) (SI.light*Λ) B₀
      (r.system.B t - r.system.B 0)

include wall pl in
theorem field_bound (hd : d.Every)
    (w : Tube (core v.R v.z) (core v.S v.w) B (SI.light*23) M (SI.light*Λ) bad) :
    r.FieldBound ((‖electricUnit ε‖ * K₁)^2 * M) ((2*(‖magneticUnit ε‖ * K₁))^2 * M) := by
  intro t ht
  obtain ⟨me,mb,be,bb⟩ := r.field_caps wall d hd ht
  obtain ⟨_,m₀,_,b₀⟩ := r.field_caps wall d hd (left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 10))
  have md := wall.wall.op.measurableSet.preimage (show Measurable (Dilation.back (SI.light*Λ))
    by unfold Dilation.back; fun_prop)
  have off : ∀ᵐ z ∂volume.restrict (Dilation.back (SI.light*Λ) ⁻¹' W), z ∉ bad →
      r.system.E t z = 0 ∧ (r.system.B t - r.system.B 0) z = 0 := by
    filter_upwards [ae_restrict_mem md,ae_restrict_of_ae (r.fields_off_collar wall pl ht),
      ae_restrict_of_ae r.initial] with z hz h h₀ k
    have q := h hz fun y => k (collar_subset w (by linarith [ht.2] : t+13 ≤ 23) y)
    exact ⟨q.1,sub_eq_zero.mpr (q.2.trans (h₀ hz).2.symm)⟩
  have pd := mul_pos light_pos pl
  refine ⟨square_bound pd w me be (off.mono fun _ h k => (h k).1),
    square_bound pd w (mb.sub m₀) ?_ (off.mono fun _ h k => (h k).2)⟩
  filter_upwards [bb,b₀] with z h k
  rw [Pi.sub_apply,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add h k)

include wall in
/-- Constants are chosen before dilation and work for every certified choice
of representatives, sample and measuring ceiling. -/
theorem uniform_fields {C₀ : ℝ} (b : LaunchCap.Bounds v H C₀)
    (mh : Measurable H) (hL : Q < L) (h : ∀ i, Measurable (rate i))
    (sg : Sample.Singular L rate) (P : Parameters) (N ε : ℝ)
    (reg : Regular B) (ba : closure B ⊆ core v.R v.z) :
    ∃ E₀ B₀ : ℝ, 0 ≤ E₀ ∧ 0 ≤ B₀ ∧ ∀ᶠ Λ : ℝ in atTop,
      ∀ {a : Rel.Kernel.Preparation} {c : ℝ} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
        {P₀ R C tol : ℝ} {s : Sensors} (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol),
          r.FieldBound E₀ B₀ := by
  obtain ⟨K₁,_,obs⟩ := CompleteRun.observed b wall mh hL h sg P N (chargeUnit ε)
  obtain ⟨M,pm,good⟩ := common_collar v reg ba
  refine ⟨(‖electricUnit ε‖ * K₁)^2 * M,(2*(‖magneticUnit ε‖ * K₁))^2 * M,
    by positivity,by positivity,?_⟩
  filter_upwards [obs,good,eventually_gt_atTop 0] with Λ o k p a c x y P₀ R C tol s r
  obtain ⟨d,hd⟩ := o r.run (Dilation.back (SI.light*Λ) ⁻¹' W)
  obtain ⟨bad,w⟩ := k
  exact r.field_bound wall p d hd w

end MeteredRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
