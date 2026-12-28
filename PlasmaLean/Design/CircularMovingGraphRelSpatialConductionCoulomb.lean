/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionSection

/-! # SI electric displacement and charge transfer on true cuts -/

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

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

theorem vessel_integrable (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (pl : 0 < Λ) {t : ℝ} (ht : t ∈ Icc 0 10) :
    Integrable (vesselE r t) := by
  let A := Dilation.back (SI.light*Λ) ⁻¹' W
  have m : MeasurableSet A :=
    w.wall.op.measurableSet.preimage (by unfold Dilation.back; fun_prop)
  have : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.mpr
      (lt_of_le_of_lt (measure_mono (subset_closure (s:=A)))
        (Dilation.scale_compact (mul_pos light_pos pl) w.wall.cp).measure_lt_top).ne
  let u := forced (r.run.run 0).u₀ (fun s => -r.run.J s) t
  have i : IntegrableOn (fun z => electricUnit ε • readE (u (Spatial.back z))) A :=
    (((RelBackground.scaled_mem light_pos (readE.comp_memLp u)).const_smul
      (electricUnit ε)).restrict A).integrable (by norm_num)
  apply (integrable_indicator_iff m).mpr
  apply i.congr
  filter_upwards [ae_restrict_mem m,ae_restrict_of_ae (r.certified.fields t ht)] with z hz a
  exact (a hz).1.symm

/-- SI normal electric displacement in the vessel, masked to the same
half-space as the current density. -/
def normalD (t : ℝ) (z : Space) :=
  if 0 < z 0 then ε * vesselE r t z 1 else 0

/-- Electric displacement flux through the meridional half-plane in coulombs. -/
def coulombs (t : ℝ) := plane (normalD r t)

theorem normalD_int (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (pl : 0 < Λ) {t : ℝ} (ht : t ∈ Icc 0 10) :
    Integrable (normalD r t) := by
  have m : MeasurableSet {z : Space | 0 < z 0} := measurableSet_lt measurable_const (by fun_prop)
  exact ((((EuclideanSpace.proj 1 : Space →L[ℝ] ℝ).integrable_comp
    (vessel_integrable r w pl ht)).const_mul ε).indicator m)

theorem coulombs_int (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (pl : 0 < Λ) {t : ℝ} (ht : t ∈ Icc 0 10) :
    Integrable (coulombs r t) :=
  plane_int (normalD_int r w pl ht)

theorem flux_sections (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (pl : 0 < Λ) {h : ℝ} {f : ℝ → ℝ} (p : Profile h f)
    {t : ℝ} (ht : t ∈ Icc 0 10) :
    flux r (cut f) t = ∫ s, weighted (SI.light*Λ) f s * coulombs r t s := by
  obtain ⟨B,_,b⟩ := p.bound
  have pd := mul_pos light_pos pl
  rw [coulombs,← plane_weight (normalD_int r w pl ht)
    (weighted_cont _ p.regular.continuous).measurable (weighted_bound pd b),flux,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [cut_dot pd,normalD]
  split <;> ring

theorem amperes_meas (he : 0 < ε) :
    StronglyMeasurable (Function.uncurry (amperes r)) := by
  have m : Measurable (fun u : (ℝ × ℝ) × Cone.Tangent =>
      (u.1.1,slice (u.2,u.1.2))) :=
    (measurable_fst.comp measurable_fst).prodMk (slice.measurable.comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact ((flow_meas r he).comp m).stronglyMeasurable.integral_prod_right'

theorem amperes_space_time (he : 0 < ε) (pl : 0 < Λ)
    {t u : ℝ} (ht : t ∈ Icc 0 10) (hu : u ∈ Icc 0 10) :
    Integrable (Function.uncurry (amperes r))
      ((volume.restrict (Ioc t u)).prod volume) := by
  have m := (amperes_meas r he).aestronglyMeasurable
    (μ:=(volume.restrict (Ioc t u)).prod volume)
  have e := ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=t) (b:=u))
  have j (s) (hs : s ∈ Ioc t u) : s ∈ Icc 0 10 := ⟨ht.1.trans hs.1.le,hs.2.trans hu.2⟩
  refine (integrable_prod_iff m).mpr
    ⟨e.mono (fun s hs => amperes_integrable r he pl (j s hs)),?_⟩
  apply (integrable_const (μ:=volume.restrict (Ioc t u)) (cap ε P N L *
    volume.real (MeteredRun.collar v (SI.light*Λ) (SI.light*13)))).mono'
    m.norm.integral_prod_right'
  filter_upwards [e] with s hs
  obtain ⟨i,b⟩ := flow_slice r he pl (j s hs)
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact (plane_norm i).trans b


end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
