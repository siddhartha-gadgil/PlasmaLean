/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPreserved

/-! # Existence with the two marked nested cells preserved for the entire pulse -/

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
variable {τ β c e M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x e M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial MeteredRun LocalEnergy

/-- The open collar is chosen before the two launch spectra, charge,
scattering rates, sensors, layer width and length scale. -/
def Preserves (v : Device τ β) (W : Set Space) : Prop :=
    ∃ u : Traces v, ∃ J : Gaps u, ∃ M : ℝ, ∃ S : ℝ → Ray.MatrixField,
      Fitted J W M S ∧
      ∀ {c : ℝ} (x : Zone v.a c 1) (y : Zone v.a c 0.9) {ε : ℝ}, 0 < ε →
      ∃ b : Family J x (chargeUnit ε) M 10, Covers b y ∧
      ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∃ L₀ > b.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      ∀ᶠ w in atTop, ∀ᶠ Λ in atTop,
        ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3),
          ∃ f, d.Preserved y f

theorem ten_second_preserved (v : Device τ β) :
    ∃ r > (0:ℝ), ∀ W ⊆ thickening r (faces v), IsOpen W → faces v ⊆ W → Preserves v W := by
  obtain ⟨r,p,k⟩ := clear_layers v
  refine ⟨r,p,?_⟩
  intro W j o i
  obtain ⟨u,J,M,S,a,h⟩ := ten_second_balanced v o i
  refine ⟨u,J,M,S,a,?_⟩
  intro c x y ε pe
  obtain ⟨b,cover,f⟩ := h x y pe
  refine ⟨b,cover,?_⟩
  intro α ha
  obtain ⟨L₀,l,g⟩ := f α ha
  refine ⟨L₀,l,?_⟩
  intro L pL F pF hi
  have sg := (cube_rates ha rfl L).2.2
  filter_upwards [g L pL F pF hi] with w v₀
  filter_upwards [v₀,k W j w] with Λ m clear
  obtain ⟨d⟩ := m
  obtain ⟨z,trace⟩ := d.evolution.every b.box sg
  exact ⟨d,_,d.preserved cover trace sg clear⟩

/-- Existence for arbitrarily thin positive fixed reference collars. -/
theorem thin_preserved (v : Device τ β) :
    ∃ r > (0:ℝ), ∀ δ ∈ Ioc (0:ℝ) r, Preserves v (thickening δ (faces v)) := by
  obtain ⟨r,p,h⟩ := ten_second_preserved v
  exact ⟨r,p,fun _ k => h _ (thickening_mono k.2 _) isOpen_thickening
    (self_subset_thickening k.1 _)⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
