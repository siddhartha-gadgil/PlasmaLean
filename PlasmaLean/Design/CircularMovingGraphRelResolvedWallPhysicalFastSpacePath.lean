/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastLocalize
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFitted

/-! # Stability of the positionwise flow for different initial cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast
variable {Y Z : Pulse.Exterior.Profile} {U V : ℝ → Cell}
    {f g : Species.Momentum → ℝ} {s t ρ : ℝ} {z z' : Space}
    {A : Set Space} {ψ : Weight}
theorem path_cost {A B U V : ℝ → RelJump.Square} {a : TrialSource b hi}
    (ca : ContinuousOn A (Icc (0 : ℝ) 10)) (cb : ContinuousOn B (Icc (0 : ℝ) 10))
    (e : CostAt b L hi K)
    (fa : ∀ s ∈ Ioo (0 : ℝ) 10, HasDerivAt A (U s) s ∧ LocalRHS a L s (A s) (U s))
    (fb : ∀ s ∈ Ioo (0 : ℝ) 10, HasDerivAt B (V s) s ∧ LocalRHS a L s (B s) (V s))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 10) : ‖A t - B t‖ ≤ ‖A 0 - B 0‖ * Real.exp (K * t) := by
  let D := fun t => A t - B t
  have c : ContinuousOn D (Icc (0 : ℝ) 10) := ca.sub cb
  obtain h|p := ht.1.eq_or_lt
  · simp [← h]
  have u : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖D t‖ ≤ ‖D s‖ * Real.exp (K*(t-s)) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)]
      with s hs lt
    have i : Ico s t ⊆ Ioo (0 : ℝ) 10 := fun r hr => ⟨lt_of_lt_of_le hs hr.1,hr.2.trans_le ht.2⟩
    rw [← gronwallBound_ε0]
    refine norm_le_gronwallBound_of_norm_deriv_right_le (f':=fun r => U r - V r)
      (c.mono (Icc_subset_Icc (le_of_lt hs) ht.2))
      (fun r hr => ((fa r (i hr)).1.sub (fb r (i hr)).1).hasDerivWithinAt)
      le_rfl (fun r hr => ?_) t ⟨le_of_lt lt,le_rfl⟩
    rw [add_zero]
    exact LocalRHS.lipschitz e (fa _ (i hr)).2 (fb _ (i hr)).2
  have l : Tendsto D (𝓝[>] (0 : ℝ)) (𝓝 (D 0)) := by
    apply (c 0 (left_mem_Icc.mpr (by norm_num))).mono_of_mem_nhdsWithin
    exact mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 10 by norm_num))))
      (fun r v => ⟨le_of_lt v.1,le_of_lt v.2⟩)
  have z := le_of_tendsto_of_tendsto tendsto_const_nhds
    (l.norm.mul (show Continuous (fun s => Real.exp (K*(t-s))) by fun_prop).continuousWithinAt) u
  simpa only [D,sub_zero] using z

def boxFactor (A : Set Space) := volume A ^ (1 / (2 : ℝ≥0∞)).toReal

theorem lift_norm (m : MeasurableSet A) (c : Measurable f) :
    eLpNorm ((onException A).indicator (f ∘ Prod.snd)) 2 Species.ν =
      boxFactor A * eLpNorm f 2 Species.μ := by
  have j : onException A = A ×ˢ (univ : Set Species.Momentum) := by
    ext z
    simp [onException]
  rw [j,eLpNorm_indicator_eq_eLpNorm_restrict
    ((m.prod MeasurableSet.univ).nullMeasurableSet)]
  change eLpNorm (f ∘ Prod.snd) 2 ((volume.prod Species.μ).restrict (A ×ˢ univ)) = _
  rw [← Measure.restrict_prod_eq_prod_univ,← eLpNorm_map_measure
    c.aestronglyMeasurable measurable_snd.aemeasurable,Measure.map_snd_prod,
    Measure.restrict_apply_univ,eLpNorm_smul_measure_of_ne_zero_of_ne_top
      (by norm_num) (by norm_num)]
  rfl

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
