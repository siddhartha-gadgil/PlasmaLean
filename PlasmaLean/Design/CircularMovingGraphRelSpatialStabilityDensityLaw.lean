/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityRadialReference

/-! # The common unit-density radial launch law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

namespace Invariance


open Rel.Kernel
variable {a : Preparation} {c ρ : ℝ} (x : Zone a c 1) (z : Zone a c ρ)

private theorem empty_start {n : ℝ} (u : Zone a c n) (i : Fin 6)
    (h : ![(1:ℝ)/2,1/2,1,0,0,0] i = 0) : initialLaw u i = 0 := by
  have : IsFiniteMeasure (initialLaw u i) := initial_finite u i
  exact Measure.measure_univ_eq_zero.mp
    ((measureReal_eq_zero_iff).mp ((congrFun (initial_counts u) i).trans h))

theorem common_law (i : Fin 6) : initialLaw z i = initialLaw x i := by
  have h : (0:ℝ) ∈ Icc 0 10 := by simp
  fin_cases i
  · change z.deuterons 0 = x.deuterons 0
    simp only [Zone.deuterons,survivorLaw,show z.u 0 = fun _ => 1 from funext z.d.init₁,
      show x.u 0 = fun _ => 1 from funext x.d.init₁]
  · change z.tritons 0 = x.tritons 0
    simp only [Zone.tritons,survivorLaw,show z.v 0 = fun _ => 1 from funext z.d.init₂,
      show x.v 0 = fun _ => 1 from funext x.d.init₂]
  · change z.electronFlow 0 = x.electronFlow 0
    rw [z.electronFlow_eq h,x.electronFlow_eq h]
    simp only [Zone.electrons,Control.profile,Rel.Profile.law,Calibrated.blend,
      z.control.launch,x.control.launch]
    rfl
  all_goals exact (empty_start z _ rfl).trans (empty_start x _ rfl).symm

/-- The density parameter rescales all launch populations. -/
theorem proportional :
    ∀ᵐ y ∂Species.μ, (inventory z).cell 0 y = ρ * distribution x 1 y := by
  apply all_species_ae
  intro i
  have j := Measure.ae_count_iff.mp (L1.integrable_coeFn ((inventory z).cell 0)).prod_right_ae i
  have k : Continuous (fun y => ρ * distribution x 1 (i,y)) :=
    continuous_const.mul ((dist_cont x 1).comp (continuous_const.prodMk continuous_id))
  apply ae_eq_of_integral_contDiff_smul_eq j.locallyIntegrable k.locallyIntegrable
  intro g a _
  simp only [smul_eq_mul,mul_comm (g _)]
  rw [(inventory z).test (by simp : (0:ℝ) ∈ Icc 0 10) i g a.continuous.measurable,
    species_zero,common_law x z i]
  simp_rw [mul_assoc ρ,integral_const_mul,dist_eval x 1 i g a.continuous.measurable,one_mul]

end Invariance

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
