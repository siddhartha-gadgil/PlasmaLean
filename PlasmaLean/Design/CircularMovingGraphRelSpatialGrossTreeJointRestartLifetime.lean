/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartOccupancy

/-! # Strict lifetimes and pulse-end survival of the auxiliary segments -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


namespace Restart

variable {a₁ a₂ : ℝ → ℝ} {h : Space → ℝ} {c : Cuts.Capped W}


open Stochastic

variable {t : ℝ} {B : Set Enlarged} {f : State → ℝ≥0∞}


def start (x : Arc) := initialPhase x.1

theorem start_meas : Measurable start := initialPhase_meas.comp measurable_fst

theorem arc_entries (p : Cohort D y i a F U) :
    (arcs F).map start = injected D y i a + restarts D y i a := by
  change (arcs F).map (initialPhase ∘ Prod.fst) = _
  rw [← Measure.map_map initialPhase_meas measurable_fst,arcs_parent p,p.entries]

theorem arcs_valid (p : Cohort D y i a F U) :
    ∀ᵐ x ∂arcs F, (start x).1 ∈ Ioo (0:ℝ) 10 ∧ (start x).1 ≤ x.2 ∧
      x.2 ≤ 10 ∧ (state x).1 = x.2 := by
  have k : ∀ᵐ t ∂clock, t ≤ 10 := by
    apply ae_add_measure_iff.mpr
    refine ⟨(withDensity_absolutelyContinuous _ _).ae_le ?_,?_⟩
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun _ h => h.2
    apply ae_iff.mpr
    rw [smul_apply,Measure.dirac_apply]
    simp
  have j := p.sde.toProcess.histories
  rw [← p.sde.projection] at j
  have z := (p.starts.and p.ends).and (ae_of_ae_map measurable_fst.aemeasurable j)
  have l : ∀ᵐ x ∂(enlargedLaw F).prod clock, x.2 ≤ 10 :=
    Measure.quasiMeasurePreserving_snd.ae k
  filter_upwards [ae_restrict_mem forward_meas,ae_restrict_of_ae l,ae_restrict_of_ae
    (Measure.quasiMeasurePreserving_fst.ae z)] with x e f g
  have u : (x.1.1 first).1 ≤ x.2 := e
  have v : x.2 ≤ (x.1.1 last).1 := f.trans_eq g.1.2.symm
  refine ⟨g.1.1,u,f,?_⟩
  exact (g.2.2.2.2.2.2.2.2 _ ⟨g.1.1.1.le.trans u,f⟩).trans
    (by rw [min_eq_left v,max_eq_right u])

theorem acts_time (p : Cohort D y i a F U) {r : State → ℝ}
    (m : Measurable r) (b : ∀ x, r x ∈ Icc 0 3) :
    ∀ᵐ x ∂acts F r, (start x).1 ∈ Ioo (0:ℝ) 10 ∧
      (start x).1 < x.2 ∧ x.2 < 10 ∧ (state x).1 = x.2 := by
  have := p.sde.finite
  have j : ∀ᵐ x ∂(enlargedLaw F).prod labTime, x.2 ≠ origin x.1 ∧ x.2 ≠ 10 := by
    apply (Measure.ae_prod_iff_ae_ae
      ((measurableSet_eq_fun measurable_snd (origin_meas.comp measurable_fst)).compl.inter
        (measurableSet_eq_fun measurable_snd measurable_const).compl)).mpr
    filter_upwards with x
    change ∀ᵐ t ∂labTime, t ≠ origin x ∧ t ≠ 10
    exact ae_restrict_of_ae ((volume.ae_ne (origin x)).and (volume.ae_ne (10:ℝ)))
  have e : ∀ᵐ x ∂exposure F, x.2 ≠ origin x.1 ∧ x.2 ≠ 10 := by
    rw [exposure,prod_withDensity_right survival_meas]
    exact ae_restrict_of_ae ((withDensity_absolutelyContinuous _ _).ae_le j)
  filter_upwards [(ae_mono (acts_le F m b) (arcs_valid p)),
    (withDensity_absolutelyContinuous _ _).ae_le e] with x l k
  exact ⟨l.1,lt_of_le_of_ne l.2.1 k.1.symm,lt_of_le_of_ne l.2.2.1 k.2,l.2.2.2⟩

end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
