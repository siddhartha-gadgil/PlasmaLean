/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossRoundExposure

/-! # Local balances of particle counts and laboratory energy -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Cone
open scoped Interval

variable {D W : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g k : Space → ℝ} {f : ℝ × Space → ℝ}


/-- A weak balance with a finite speed bound on its current.
The source may have either sign. The density need not be jointly
continuous, or even jointly measurable in the supplied representative. -/
structure Channel (W : Set Space) (M : ℝ) (ρ S : ℝ → Space → ℝ)
    (J : ℝ → Space → Space) : Prop extends Balance W 10 M ρ S J where
  speed : ∀ t ∈ I, ∀ᵐ x ∂volume.restrict W, ‖J t x‖ ≤ SI.light * ρ t x

def slice (f : ℝ × Space → ℝ) (t : ℝ) (x : Space) := f (t,x)

def tested (f : ℝ × Space → ℝ) (ρ : ℝ → Space → ℝ) (t : ℝ) :=
  testMass (slice f t) ρ t

theorem smooth (c : ContDiff ℝ ∞ f) (t : ℝ) : ContDiff ℝ ∞ (slice f t) :=
  c.comp (contDiff_const.prodMk contDiff_id)

theorem compact (d : Regular D) (h : tsupport g ⊆ D) : HasCompactSupport g :=
  d.bd.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) (h.trans subset_closure)

theorem restrict_test (s : tsupport g ⊆ D) (ρ : ℝ → Space → ℝ) (t : ℝ) :
    testMass g ρ t = ∫ x in D, g x * ρ t x :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (mt (@s x) hx),zero_mul]).symm

theorem integrable_mul (d : Regular D) (c : Continuous g)
    (m : Measurable (ρ t)) (h : ∀ᵐ x ∂volume.restrict D, ‖ρ t x‖ ≤ M) :
    IntegrableOn (fun x => g x * ρ t x) D := by
  obtain ⟨B,b⟩ := d.bd.isCompact_closure.exists_bound_of_continuousOn c.continuousOn
  have i := IntegrableOn.of_bound (μ:=volume) d.bd.measure_lt_top m.aestronglyMeasurable M h
  refine i.bdd_mul c.aestronglyMeasurable (c:=B) ?_
  filter_upwards [ae_restrict_mem d.op.measurableSet] with x hx
  exact b x (subset_closure hx)

theorem test_error (d : Regular D) (cg : Continuous g) (ck : Continuous k)
    (sg : tsupport g ⊆ D) (sk : tsupport k ⊆ D)
    (m : Measurable (ρ t)) (h : ∀ᵐ x ∂volume.restrict D, ‖ρ t x‖ ≤ M)
    {ε : ℝ} (b : ∀ x ∈ D, ‖g x-k x‖ ≤ ε) :
    ‖testMass g ρ t - testMass k ρ t‖ ≤ volume.real D * (ε*M) := by
  rw [restrict_test sg,restrict_test sk,← integral_sub
    (integrable_mul d cg m h) (integrable_mul d ck m h)]
  have i := integrableOn_const (C:=ε*M) (d.bd.measure_lt_top (μ:=volume)).ne
  rw [← smul_eq_mul,← setIntegral_const]
  apply norm_integral_le_of_norm_le i
  filter_upwards [ae_restrict_mem d.op.measurableSet,h] with x hx r
  rw [← sub_mul,norm_mul]
  exact mul_le_mul (b x hx) r (norm_nonneg _) ((norm_nonneg _).trans (b x hx))

end Gross.Cone

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
