/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureScale
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMeasured

/-! # The complete SI power ledger for the measured solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}
open Rel.Kernel.Local.Reaction
open Rel.Transfer.Sensors (shift)
open Flight MaxwellGroup RelJump
variable {P : Rel.Kernel.Local.Reaction.Parameters} {s : Rel.Transfer.Sensors}
  {P₀ R N Q A B δ : ℝ} {k : MaxwellGroup.Kernel}
  {pw : 0 < w} {pl : 0 < Λ} {p : (0:ℝ) ≤ 10}
  {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
  {V : ℝ → Cell}


open Average (Spacetime)
open Pulse.Discrepancy
open LaunchCap

open Pulse.Transport Pulse.Every
open Column.Sheet
open Stability (slabMeasure homogeneous slab_finite homogeneous_lp expanded AtTime CellsClose)
variable {D₀ : Set Space} {U : ℝ → Space → Cell}

open Column SheetRun
open Rel.Transfer (Sensors)
variable {M F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
  {W : Set Space} {S₀ : ℝ → Ray.MatrixField} {b₀ : Family J x e M 10}

open Rel.Transfer PhaseData


open Pulse.Spatial Cuts
variable {b₁ : Family J x (chargeUnit ε) M 10}
  {d : BalancedPulse b₁ W S₀ w Λ L F hi rate} {r₁ : Measurement d}


theorem Production.funded (p : Production b₀ y hi U Λ B) :
    16.398 < (∫ s in (0:ℝ)..10, mass univ (Operation.powers v.a.p b₀.P U).release s) /
      (Setup.kinetic U + ∫ z, Setup.localLoss U z) :=
  p.full.funded p.paid

theorem Production.reserve (p : Production b₀ y hi U Λ B) (t : ℝ) (ht : t ∈ Icc 0 10) :
    0.00004*Setup.particles U 2*t ≤ 3500*Accounts.events v.a.p b₀.P U univ t -
      Accounts.deposited v.a.p U univ t := by
  rw [← Accounts.electrons_all]
  exact p.full.reserve t ht

theorem Measured.production (m : Measured r₁ y K C)
    (l : minimumScale b₁ y hi (C*(w+13)) < Λ) :
    Production b₁ y hi r₁.cells Λ (C*(w+13)*Λ^2) := by
  obtain ⟨g⟩ := radials b₁ m.cover d.room d.gate hi
  exact g.production d r₁.traces m.bulk l

theorem measured_output (b : Family J x (chargeUnit ε) M 10) (y : Zone v.a c 0.9)
    (L : ℝ) (hi : Rel.Collision.A+7000 ≤ F) (C w : ℝ) :
    ∀ᶠ Λ : ℝ in atTop,
      ∀ {W : Set Space} {S : ℝ → Ray.MatrixField} {rate : Fin 6 → ℝ → ℝ}
        {d : BalancedPulse b W S w Λ L F hi rate} {r : Measurement d} {K : ℝ},
        Measured r y K C → Production b y hi r.cells Λ (C*(w+13)*Λ^2) := by
  filter_upwards [eventually_gt_atTop (minimumScale b y hi (C*(w+13)))] with Λ l
  exact fun m => m.production l

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
