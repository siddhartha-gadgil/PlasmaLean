/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossRecord

/-! # Gross marked transport and signed all-cut bounds at one scale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Device

variable {τ b : ℝ} (d : Device τ b)

/-- The signed all-cut test and both absolute marked-surface tests
hold on the same device, at the same size and positive perturbation
radius, for each setting in the given finite list. -/
def GrossScenarios : Prop :=
  let I := Icc (52000:ℝ) 52002
  ∃ x : ∀ c : I, Zone d.a c.val 1, ∃ y : ∀ c : I, Zone d.a c.val 0.9,
    (∀ c, Homogeneous (x c) ∧ Homogeneous (y c) ∧
      Reacting (x c) (y c) pulsePermeability d.v d.H) ∧
    ∀ ε : ℝ, 0 < ε →
    (∀ c, LaunchJumps (x c) (y c) ε d.v d.H ∧
      d.RobustOperation (x c) (y c) ε d.markedCuts) ∧
    ∀ (ι : Type) [Finite ι] (w : ι → I) (α : ι → Fin 6 → ℝ), (∀ i j, 0 ≤ α i j) →
      ∀ e m z f frac joules : ℝ, 0 < e → 0 < m → 0 < z → 0 < f → 0 < frac → 0 < joules →
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ Λ : ℝ in atTop,
        ∀ i, d.GrossSize (x (w i)) frac joules Λ ∧
          d.NetReadyFor (x (w i)) (y (w i)) ε (α i) e m z f frac joules δ Λ

theorem NetScenarios.with_gross (h : d.NetScenarios) : d.GrossScenarios := by
  obtain ⟨x,y,k,w⟩ := h
  refine ⟨x,y,k,?_⟩
  intro ε he
  obtain ⟨u,h⟩ := w ε he
  refine ⟨u,?_⟩
  intro ι _ a α pos e m z f frac joules pe pm pz pf pn pj
  have small (i : ι) := d.gross_size (x (a i)) pn pj
  filter_upwards [h ι a α pos e m z f frac joules pe pm pz pf pn pj] with δ test
  filter_upwards [eventually_all.mpr small,test] with Λ size g i
  exact ⟨size i,g i⟩

end Device

theorem ten_second_gross_transport (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ d : Device τ b, d.TenSeconds ∧ d.RobustBurn ∧ d.Scenarios ∧ d.NetScenarios ∧
      d.GrossScenarios := by
  obtain ⟨d,h,g,s,n⟩ := ten_second_net_transport τ b pt pb
  exact ⟨d,h,g,s,n,n.with_gross d⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
