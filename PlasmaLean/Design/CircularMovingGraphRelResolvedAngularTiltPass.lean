/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPhysicalField

/-! # Measurements from eventual approximation bounds -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial
variable {R P₀ N Q C₀ : ℝ} {P : Parameters} {s : Sensors}
    {pw : 0 < w} {pl : 0 < Λ} {p : 0 ≤ T} {f₀ : Total}


namespace Solution
variable (r : Solution v pw pl e T p P P₀ R N Q L s rate f₀ T)

theorem pass_eventual_bound {B t : ℝ} (ht : t ∈ Ico 0 T)
    (b : ∀ᶠ n in atTop, ∀ s ∈ Icc 0 (r.run n).time, ∀ x, ‖(r.k n).observe (r.path n s) x‖ ≤ B) :
    ∀ᵐ x, ‖forced (field v pw pl) (fun s => -r.J s) t x‖ ≤ B := by
  have c := MaxwellGroup.Kernel.blend_tendsto (fun n => r.unit (r.z n))
    (r.thin.comp r.sample.mono.tendsto_atTop) (r.field_history ht)
  obtain ⟨m,j,g⟩ := (tendstoInMeasure_of_tendsto_Lp c).exists_seq_tendsto_ae
  have reach := j.tendsto_atTop.eventually
    (r.sample.mono.tendsto_atTop.eventually (r.sample.reach t ht.2))
  filter_upwards [g,ae_all_iff.mpr (fun n => (r.k n).blend_observe (r.path n t))] with x tx hx
  apply le_of_tendsto tx.norm
  filter_upwards [reach,j.tendsto_atTop.eventually (r.sample.mono.tendsto_atTop.eventually b)]
    with n hn bn
  exact (congrArg norm (hx (r.z (m n)))).trans_le (bn t ⟨ht.1,hn⟩ x)

end Solution

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
