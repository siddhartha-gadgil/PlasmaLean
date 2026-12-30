/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedShield
public import PlasmaLean.Design.CircularMovingGraphRelSpatialMeasured

/-! # Pass the smoothed field bound to the actual kinetic solution -/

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

def path (n : ℕ) :=
  extend (r.run n).pos.le (prefixHistory (r.run n).le (r.run n).u)

theorem field_history {t : ℝ} (ht : t ∈ Ico 0 T) :
    Tendsto (fun n => r.path (r.z n) t) atTop
      (𝓝 (forced (field v pw pl) (fun s => -r.J s) t)) := by
  have bd (n) : P.A+(r.run n).time*N ≤ P.A+T*N :=
    add_le_add_right (mul_le_mul_of_nonneg_right (r.run n).le (r.run n).source.safe.growth) _
  have j := r.sample.global_fields (src := fun n => (r.run n).source.prefix (r.run n).le)
    (M := fun _ => P.A) (N := fun _ => N) (R₀ := Λ * R)
    (δ := r.ε) (p := fun n => (r.run n).pos.le) (D := fun n => (r.run n).D)
    (x := fun _ => f₀) (Y := fun _ => field v pw pl)
    (u := fun n => prefixHistory (r.run n).le (r.run n).u)
    (fun n => (r.run n).pulse) r.whole.timeInt r.whole.current bd r.unit r.thin tendsto_const_nhds ht
  exact j.tendsto_at ⟨ht.1,le_rfl⟩

theorem pass_bound {B t : ℝ} (ht : t ∈ Ico 0 T)
    (b : ∀ n, ∀ s ∈ Icc 0 (r.run n).time, ∀ x, ‖(r.k n).observe (r.path n s) x‖ ≤ B) :
    ∀ᵐ x, ‖forced (field v pw pl) (fun s => -r.J s) t x‖ ≤ B := by
  have c := MaxwellGroup.Kernel.blend_tendsto (fun n => r.unit (r.z n))
    (r.thin.comp r.sample.mono.tendsto_atTop) (r.field_history ht)
  obtain ⟨m,j,g⟩ := (tendstoInMeasure_of_tendsto_Lp c).exists_seq_tendsto_ae
  have reach := j.tendsto_atTop.eventually
    (r.sample.mono.tendsto_atTop.eventually (r.sample.reach t ht.2))
  filter_upwards [g,ae_all_iff.mpr (fun n => (r.k n).blend_observe (r.path n t))] with x tx hx
  apply le_of_tendsto tx.norm
  filter_upwards [reach] with n hn
  exact (congrArg norm (hx (r.z (m n)))).trans_le (b _ t ⟨ht.1,hn⟩ x)

end Solution

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
