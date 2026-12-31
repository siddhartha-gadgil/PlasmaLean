/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionTaylor

/-! # Integration of the induced field on normalized time -/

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
open scoped Classical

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
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Exposure
open Onset.Relaxation
namespace Moment
open Spectral.Full (decay decay_cont)

variable {a₀ : Preparation} {Z₀ : Zone a₀ c 1} {q R G₀ : ℝ}
    {Ω : Set Space} {Y₀ : Data} (l : SpatialLaunch Z₀ q R G₀ K Ω Y₀)
    {X : Species.Phase → ℝ}

open Spectral.Full (stage decode realTime)

def dipoleCurl (A : Fin 6 → ℝ≥0∞) :=
  induced l 0 (A 0) + induced l 2 (A 2)

theorem dipoleCurl_cont : Continuous (dipoleCurl l) :=
  ((induced_cont l 0).comp (continuous_apply 0)).add
    ((induced_cont l 2).comp (continuous_apply 2))

def lag (A : Fin 6 → ℝ≥0∞) (s : ℝ) :=
  (1-s) • dipoleCurl l (stage (decode A) s)

/-- Magnetic coefficient, as the time integral of the exposed curl
with the remaining time as weight. -/
def induction (A : Fin 6 → ℝ≥0∞) :=
  ∫ s in Ioc (0:ℝ) 1, lag l A s

theorem lag_cont (A : Fin 6 → ℝ≥0∞) : Continuous (lag l A) :=
  (continuous_const.sub continuous_id).smul
    ((dipoleCurl_cont l).comp (Spectral.Full.stage_cont _))

theorem induction_cont : Continuous (induction l) := by
  obtain ⟨B,k⟩ := isCompact_univ.exists_bound_of_continuousOn (dipoleCurl_cont l).continuousOn
  rw [continuous_iff_continuousAt]
  intro A
  rw [ContinuousAt,tendsto_iff_seq_tendsto]
  intro f v
  refine tendsto_integral_of_dominated_convergence (fun _ => B) ?_ ?_ ?_ ?_
  · intro n
    exact (lag_cont l (f n)).aestronglyMeasurable
  · exact integrableOn_const measure_Ioc_lt_top.ne
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s i
    rw [lag,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr i.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 i.1.le)).trans
      (k _ (mem_univ _))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s i
  exact tendsto_const_nhds.smul ((dipoleCurl_cont l).continuousAt.tendsto.comp
    ((Spectral.Full.stage_cube i.1).continuousAt.tendsto.comp v))

theorem induction_magnetic (A : Fin 6 → ℝ≥0∞) :
    Onset.project (induction l A) = 0 := by
  rw [induction,← Onset.project.integral_comp_comm ((lag_cont l A).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self)]
  simp [lag,dipoleCurl,induced_magnetic]

theorem induction_only (A B : Fin 6 → ℝ≥0∞) (h : A 0 = B 0) (g : A 2 = B 2) :
    induction l A = induction l B := by
  simp [induction,lag,dipoleCurl,stage,decode,h,g]

end Moment

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
