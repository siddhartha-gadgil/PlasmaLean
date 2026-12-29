/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxScan

/-! # A simultaneous family of interval readings for the same pulse -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

namespace Aperture

open Conduction
variable {H h e a b u v t Λ δ : ℝ} {g : ℝ → ℝ}


variable {τ b₀ c ε : ℝ} (d : Device τ b₀)
    (x : Zone d.a c 1) (y : Zone d.a c 0.9) (P : Parameters)
    (P₀ R N Q : ℝ)


theorem scans (cal : CollarEnergy.Reference d x y ε P P₀ R N Q)
    (he : 0 < ε) (pm : 0 ≤ P.A+10*N) :
    ∃ H : ℝ, 0 < H ∧ ∀ h ∈ Ioc (0:ℝ) H, ∀ δ : ℝ, 0 < δ →
      ∃ A : Fin 6 → ℝ, (∀ i, 0 < A i) ∧ ∀ L : ℝ, ∀ᶠ Λ : ℝ in atTop,
      ∀ {C : ℝ} {s : Sensors} {α : Fin 6 → ℝ}, (∀ i, A i ≤ α i) →
      ∀ r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ,
        Scan r H h δ := by
  obtain ⟨u,pu,z⟩ := intervals d x y P P₀ R N Q cal he pm
  obtain ⟨w,pw,k⟩ := Conduction.meridian d.wall
  refine ⟨min u w,lt_min pu pw,?_⟩
  intro b hb δ pd
  have h₀ := hb.1
  have b₀ := perScale_pos d he
  obtain ⟨A,pA,g⟩ := z (δ * perScale d ε * (2*b)) (by positivity)
  refine ⟨A,pA,?_⟩
  intro L
  filter_upwards [g L,k] with Λ v f C s α j r
  refine scan r he hb.1 pd (ready_smaller f (min_le_right u w)) ?_
  exact fun _ _ p q => v j r _ _ ((le_min_iff.mp p).1) ((le_min_iff.mp q).1)

end Aperture

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
