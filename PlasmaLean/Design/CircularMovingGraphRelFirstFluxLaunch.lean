/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxEnergy

/-! # Common six-species launch law on the two sides of a pressure face -/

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

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)

theorem empty :
    initialLaw z 3 = 0 ∧ initialLaw z 4 = 0 ∧ initialLaw z 5 = 0 := by
  have s : z.slow 0 = 0 := by
    have j : z.control.ash 0 = 0 := by
      change z.s.burn 0 - z.s.fast 0 = 0
      rw [z.s.zb,z.s.zf,sub_zero]
    rw [Zone.slow,j,ENNReal.ofReal_zero,zero_smul]
  have f : z.helium 0 = 0 := by
    have : IsFiniteMeasure (z.helium 0) := (populations z.d).1.2.1 0
    exact Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff).mp
      (congrFun (initial_counts z) 4))
  have n : z.neutral 0 = 0 := by
    have : IsFiniteMeasure (z.neutral 0) := (populations z.d).2.2.1 0
    exact Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff).mp
      (congrFun (initial_counts z) 5))
  exact ⟨s,f,n⟩

theorem common_profile :
    z.electronFlow 0 = (a.p.blend (initial_mix a.ht a.fuel)).law := by
  have k : (0:ℝ) ∈ Icc 0 10 := by norm_num
  rw [z.electronFlow_eq k]
  have j : z.control.u 0 = 48-launchFuel a.ht := by
    simp [Control.u,Control.ash,Zone.control,z.s.zl,z.s.zw,z.s.zb,z.s.zf]
  have e {b : ℝ} (h : b ∈ Icc 13 31) (g : b = 48-launchFuel a.ht) :
      (a.p.blend h).law = (a.p.blend (initial_mix a.ht a.fuel)).law := by
    subst b
    rfl
  exact e _ j

/-- Variation at launch occurs only in the scalar abundance. -/
theorem common {M : ℝ} (y : Zone a c M) : initialLaw z = initialLaw y := by
  funext i
  fin_cases i
  · change z.deuterons 0 = y.deuterons 0
    rw [Zone.deuterons,Zone.deuterons,survivorLaw,survivorLaw,
      (funext z.d.init₁).trans (funext y.d.init₁).symm]
  · change z.tritons 0 = y.tritons 0
    rw [Zone.tritons,Zone.tritons,survivorLaw,survivorLaw,
      (funext z.d.init₂).trans (funext y.d.init₂).symm]
  · exact (common_profile z).trans (common_profile y).symm
  · exact (empty z).1.trans (empty y).1.symm
  · exact (empty z).2.1.trans (empty y).2.1.symm
  exact (empty z).2.2.trans (empty y).2.2.symm

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
