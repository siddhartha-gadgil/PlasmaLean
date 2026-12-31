/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionExchange

/-! # Endpoint of the electric response on the closed exposure cube -/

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

def endpoint (A : Fin 6 → ℝ≥0∞) :=
  accumulated l A 1

theorem endpoint_cont : Continuous (endpoint l) := by
  obtain ⟨B,k⟩ := isCompact_univ.exists_bound_of_continuousOn (released_cont l).continuousOn
  rw [continuous_iff_continuousAt]
  intro A
  rw [ContinuousAt,tendsto_iff_seq_tendsto]
  intro f v
  simp only [Function.comp_def,endpoint,accumulated,intervalIntegral.integral_of_le zero_le_one]
  refine tendsto_integral_of_dominated_convergence (fun _ => B) ?_ ?_ ?_ ?_
  · intro n
    exact (exchange_cont l (f n)).aestronglyMeasurable
  · exact integrableOn_const measure_Ioc_lt_top.ne
  · intro n
    exact Eventually.of_forall fun _ => k _ (mem_univ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s i
  exact (released_cont l).continuousAt.tendsto.comp
    ((Spectral.Full.stage_cube i.1).continuousAt.tendsto.comp v)

theorem endpoint_only (A B : Fin 6 → ℝ≥0∞) (h : A 0 = B 0) (g : A 2 = B 2) :
    endpoint l A = endpoint l B := by
  simp [endpoint,accumulated,exchange,released,stage,decode,h,g]

theorem endpoint_real (h : ∀ i, 0 ≤ α i) (p : 0 ≤ t) :
    endpoint l (realTime α t) = Relaxation.profile l (α 0*t) (α 2*t) := by
  have e (s : ℝ) (a : s ∈ Ioc 0 1) (i : Fin 6) :
      relaxed l i (stage (decode (realTime α t)) s i) =
      Relaxation.response l i (α i*t*s) := by
    rw [Spectral.Full.stage_decode a.1,realTime,relaxed,ite_eq_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg (h i) p),ENNReal.toReal_ofReal a.1.le]
  rw [endpoint,accumulated,Relaxation.profile,Relaxation.average,Relaxation.average,
    ← intervalIntegral.integral_add (Relaxation.interval l 0 (mul_nonneg (h 0) p) zero_le_one)
      (Relaxation.interval l 2 (mul_nonneg (h 2) p) zero_le_one),
    intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_fun measurableSet_Ioc fun s a => congrArg₂ (· + ·) (e s a 0) (e s a 2)

variable {A : Fin 6 → ℝ≥0∞}

theorem endpoint_zero (p : A 0 = 0) (q : A 2 = 0) : endpoint l A = 0 := by
  simp [endpoint,accumulated,exchange,released,stage,decode,p,q,relaxed,response_zero]

theorem endpoint_top (d : Loaded b W S w Λ) (p : A 0 = ⊤) (q : A 2 = ⊤) :
    endpoint d.profile.data A = entry d := by
  simp [endpoint,accumulated,exchange,released,stage,decode,p,q,relaxed,launch_current]

end Moment

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
