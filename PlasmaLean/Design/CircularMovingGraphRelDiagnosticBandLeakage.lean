/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticBandProduction

/-! # Leakage from the two occupied parts of the conversion spectrum -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

namespace BandPass


/-- For this bound the response can depend on the whole momentum, with
no symmetry or monotonicity assumption. -/
structure Leakage (b : ℝ) (q : Space → ℝ) : Prop where
  meas : Measurable q
  limits : ∀ p, q p ∈ Icc 0 1
  slow : ∀ p, shellK Collision.A p ∈ Icc 0 100 → q p ≤ b
  fast : ∀ p, shellK Collision.A p ∈ Ioo 1700 6100 → q p ≤ b

variable {k t c N b : ℝ} {a : Preparation} {z : Zone a c N} {P : Parameters}
  {q : Space → ℝ} (r : Leakage b q)

include r

theorem Leakage.int (u : Mild.Cell) (i : Fin 6) :
    Integrable (fun p => u (i,p) * q p) := by
  refine (Change.Comparison.slot_int u i).mul_bdd r.meas.aestronglyMeasurable (c:=1) ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (r.limits p).1]
  exact (r.limits p).2

theorem Leakage.ash (z : Zone a c N) (t : ℝ) :
    ∀ᵐ p ∂speciesLaw z 3 t, q p ≤ b := by
  change ∀ᵐ p ∂z.slow t, q p ≤ b
  exact Measure.smul_absolutelyContinuous.ae_le
    (a.p.ash.support.mono fun p hp => r.slow p hp)

theorem Leakage.product (z : Zone a c N) (t : ℝ) :
    ∀ᵐ p ∂speciesLaw z 4 t, q p ≤ b :=
  (product_support a.ht z.d t).1.mono fun p hp => r.fast p hp

theorem Leakage.single {ν : Measure Space} [IsFiniteMeasure ν]
    (h : ∀ᵐ p ∂ν, q p ≤ b) :
    (∫ p, q p ∂ν) ∈ Icc 0 (ν.real univ * b) := by
  have a : 0 ≤ᵐ[ν] q := .of_forall fun p => (r.limits p).1
  refine ⟨integral_nonneg_of_ae a,?_⟩
  simpa only [integral_const,smul_eq_mul] using
    integral_mono_of_nonneg a (integrable_const b) h

theorem Leakage.population {u : Mild.Cell} (m : Measurements z u t)
    (h : t ∈ Icc (0:ℝ) 10) (pk : 0 < k) :
    detected q (ReactionLaw.population k u) ∈ Icc 0 (10^20 * (k⁻¹ * (N * z.s.burn t)) * b) := by
  have : IsFiniteMeasure (speciesLaw z 3 t) := by
    change IsFiniteMeasure (z.slow t)
    unfold Zone.slow
    exact ⟨by rw [smul_apply,smul_eq_mul,measure_univ,mul_one]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (speciesLaw z 4 t) := (populations z.d).1.2.1 t
  have a₃ := r.single (r.ash z t)
  have a₄ := r.single (r.product z t)
  have a : 0 < N := (by norm_num : (0:ℝ) < 0.9).trans_le z.density.1
  have s : (speciesLaw z 3 t).real univ + (speciesLaw z 4 t).real univ =
      z.s.burn t := (z.particle_counts h).2.2.1
  rw [detected]
  simp only [ReactionLaw.population,← mul_add,mul_assoc k⁻¹,add_mul]
  rw [integral_const_mul,integral_add (r.int u 3) (r.int u 4),
    m 3 q r.meas,m 4 q r.meas,← mul_add]
  refine ⟨by have := add_nonneg a₃.1 a₄.1; positivity,?_⟩
  have r₀ := add_le_add a₃.2 a₄.2
  rw [← add_mul,s] at r₀
  rw [mul_assoc _ _ b,mul_assoc _ _ b,mul_assoc _ _ b]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left r₀ a.le) (inv_pos.mpr pk).le) (by norm_num)

end BandPass

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
