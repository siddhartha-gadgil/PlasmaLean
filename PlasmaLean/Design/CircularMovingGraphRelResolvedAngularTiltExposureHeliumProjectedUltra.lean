/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveColdProbe

/-! # A common filter for every varying detector -/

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
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure

namespace Helium

namespace Sampling

abbrev Energy := MaxwellGroup.State →L[ℝ] MaxwellGroup.State →L[ℝ] ℝ

def along : Filter ℕ := (Ultrafilter.of (atTop : Filter ℕ)).toFilter

instance : along.NeBot := by unfold along; infer_instance

theorem along_le : along ≤ atTop := Ultrafilter.of_le _


theorem compact {E : Type*} [TopologicalSpace E] {K : Set E} (h : IsCompact K)
    {f : ℕ → E} (p : ∀ n, f n ∈ K) :
    ∃ x ∈ K, Tendsto f along (𝓝 x) := by
  let l := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨x,m,j⟩ := h.ultrafilter_le_nhds (l.map f)
    (by rw [Ultrafilter.coe_map,le_principal_iff]
        exact Filter.mem_map.mpr (Eventually.of_forall p))
  rw [Ultrafilter.coe_map] at j
  exact ⟨x,m,j⟩

theorem compact_real {f : ℕ → ℝ} {A : ℝ} (p : ∀ n, |f n| ≤ A) :
    ∃ x : ℝ, |x| ≤ A ∧ Tendsto f along (𝓝 x) := by
  obtain ⟨x,m,j⟩ := compact (K:=Icc (-A) A) isCompact_Icc
    (f:=f) (fun n => abs_le.mp (p n))
  exact ⟨x,abs_le.mpr m,j⟩

end Sampling

end Helium


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
