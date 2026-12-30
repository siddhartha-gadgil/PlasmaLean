/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableCausal

/-! # Minkowski volume of the causal pressure tube -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Tree.Kinetic

open Rel.Kernel.Local.Reaction Rel.Transfer
open MeteredRun Conduction Planar.Kinetic
namespace Orbit.Magnetic
open Occupation.Variable
variable {B : Space → Space} {k : Collar B} {R : Measure Book}
    {K C P V σ ρ η ζ ξ Θ H : ℝ} {i : Fin 4} {D U : Set Space} {r : Measurement d}

open Gross.Tree.Kinetic.Joint

variable {T : Set Space} {j : PulseSpecies}

variable {ℓ a₀ N Q H₀ G : ℝ}

namespace Interface
variable {O : Set Space}


theorem cone_volume (o : Surface O) :
    ∃ H > (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ D : Set Space,
      volume.real (cone (frontier O) (SI.light*Λ) ∩ D) ≤ (SI.light*Λ)^2 * H := by
  obtain ⟨e,B,p,q,h⟩ := Inward.volume_bound o
  have g := light_pos
  refine ⟨B*(SI.light*10),by positivity,?_⟩
  have t : Tendsto (fun Λ : ℝ => SI.light*10/(SI.light*Λ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop light_pos)
  have c : IsCompact (frontier O) := isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_frontier,o.regular.bd.closure.subset frontier_subset_closure⟩
  filter_upwards [t.eventually (gt_mem_nhds p),eventually_gt_atTop (0:ℝ)] with Λ a u D
  have l := mul_pos light_pos u
  have m : volume (cone (frontier O) (SI.light*Λ)) ≠ ⊤ := by
    rw [cone,← Dilation.scaled_region l]
    exact (c.cthickening.image
      (show Continuous (fun x : Space => (SI.light*Λ) • x) by fun_prop)).measure_lt_top.ne
  refine (measureReal_mono inter_subset_left m).trans ?_
  rw [cone,Dilation.volume_scale l isClosed_cthickening.measurableSet]
  exact (mul_le_mul_of_nonneg_left (h _ ⟨by positivity,a.le⟩)
    (pow_pos l 3).le).trans_eq (by field_simp)
end Interface
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
