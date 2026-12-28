/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialPersistent

/-! # Exact vacuum equations and uniqueness of the local continuous field -/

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

open Bath.Burn.Retain PlasmaLean.Contract



open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open MeteredRun Vacuum

variable {p : Poly} {u₁ u₂ : InteriorSeed p}
    {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {W : Set Space}
    {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}
    {m : Marked u₁ u₂ (v.field H) (core v.R v.z)}


/-- Restriction and a simultaneous change of spatial and magnetic units. -/
theorem vacuum_restrict {U V : Set Space} {B Z : Space → Space} {d k : ℝ}
    (h : VacuumField U B) (op : IsOpen V) (s : MapsTo (Dilation.back d) V U)
    (e : EqOn Z (k • (B ∘ Dilation.back d)) V) : VacuumField V Z := by
  have f (z : Space) (hz : z ∈ V) :
      fderiv ℝ Z z = k • d⁻¹ • fderiv ℝ B (Dilation.back d z) := by
    rw [(e.eventuallyEq_of_mem (op.mem_nhds hz)).fderiv_eq,
      fderiv_const_smul_field, Pi.smul_apply]
    exact congrArg (fun u : Space →L[ℝ] Space => k • u) (fderiv_comp_smul d⁻¹)
  have g : ContDiff ℝ 2 (Dilation.back d) := by unfold Dilation.back; fun_prop
  refine ⟨op,(contDiffOn_const.smul (h.contDiffOn.comp g.contDiffOn s)).congr e,?_,?_⟩
  · intro z hz
    have a := h.div_eq_zero _ (s hz)
    unfold fieldDiv at a ⊢
    rw [f z hz,CylAlgebra.divOp_smul,CylAlgebra.divOp_smul,a,mul_zero,mul_zero]
  intro z hz
  have a := h.curl_eq_zero _ (s hz)
  unfold fieldCurl at a ⊢
  rw [f z hz,CylAlgebra.curlOp_smul,CylAlgebra.curlOp_smul,a,smul_zero,smul_zero]

theorem MeteredRun.Undisturbed.vacuum (d : r.Undisturbed)
    (b : VacuumField (core v.R v.z) (v.field H)) (pl : 0 < Λ)
    {t : ℝ} (ht : t ∈ Icc 0 10) : VacuumField (quietCore v (SI.light*Λ)) (r.system.B t) := by
  exact vacuum_restrict (d:=SI.light*Λ) (k:=magneticUnit ε) b
    (quiet_open _ (mul_pos light_pos pl)) (fun _ h => h.1)
    (fun z h => (d.2 t ht z h.2).2)

/-- A different version of the weak magnetic field that is continuous
in the undisturbed core has exactly the same values there. -/
theorem MeteredRun.Undisturbed.unique (d : r.Undisturbed)
    (b : VacuumField (core v.R v.z) (v.field H)) (pl : 0 < Λ)
    {t : ℝ} (ht : t ∈ Icc 0 10) {F : Space → Space}
    (cf : ContinuousOn F (quietCore v (SI.light*Λ)))
    (ae : F =ᵐ[volume.restrict (quietCore v (SI.light*Λ))] r.system.B t) :
    EqOn F (r.system.B t) (quietCore v (SI.light*Λ)) := by
  have w := d.vacuum b pl ht
  exact Measure.eqOn_of_ae_eq ae cf w.contDiffOn.continuousOn
    (by rw [w.isOpen.interior_eq]; exact subset_closure)

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
