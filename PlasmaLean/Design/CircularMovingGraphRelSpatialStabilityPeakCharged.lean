/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakOffsets

/-! # Continuous limits when the neutral species does not scatter -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat.Signed

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup
variable {τ β c ε P₀ R₀ N Q D C Λ tol ρ γ η U M T J : ℝ}
    {w : Device τ β} {X : Zone w.a c 1} {Y : Zone w.a c 0.9}
    {par : Parameters} {sens : Sensors} {angle : Fin 6 → ℝ → ℝ}
    {W : Set Space}
    {run : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L sens angle W C Λ tol}
    {α : Fin 6 → ℝ} {i : Fin 6}
    {p g : Space}
open Spatial



/-- Species 5 has zero charge. Its angular diffusion coefficient drops
out of the final reconstruction of the signed current. -/
theorem charged_approximation (v : FlowData run.cells α) (he : 0 < ε)
    (pl : 0 < Λ) (active : ∀ i, i ≠ 5 → 0 < α i) (pδ : 0 < ρ) :
    Approximable (window ρ) (fun b y =>
      blur (amperes run y.1) (SI.light*b) (SI.light*y.2)) := by
  have h (i : Fin 6) : Approximable (window ρ) (fun b y =>
      (currentFactor ε * charges (chargeUnit ε) i) * reading run.cells i b y) := by
    by_cases e : i = 5
    · subst i
      intro d pd
      refine ⟨fun _ => 0,continuousOn_const,Eventually.of_forall (fun _ _ _ => ?_)⟩
      simpa [charges] using pd.le
    exact (kinetic_trace v pδ (active i e)).mul _
  exact (Approximable.sum h).congr (fun b pb y hy =>
    restored v he pl pb (Icc_subset_Icc_left pδ.le hy.1) _)

end Conduction.Transit.Heat.Signed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
