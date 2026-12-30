/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlipLimit
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceCapSurface

/-! # The sharp side limit on the patch only uses the regular physical frontier -/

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

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}


open Resolved.Maximal
variable {r : Measurement d} {A₀ D₀ U : Set Space} {G : ℝ → Phase → ℝ}
  {a₀ b₀ : I} {s δ η C : ℝ} {χ h : Space → ℝ} {u₀ : Jet Phase}

variable {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {N : ℝ}

theorem sharp_value (j : Stairs ψ κ N) (h : Space → ℝ) (ℓ : ℝ) (x : Space)
    (q : h (ℓ⁻¹ • x) ≠ 0) :
    ∀ᶠ n in atTop, gateAt (ψ n) h ℓ x = heightSign (atScale h ℓ) x := by
  filter_upwards [j.limit.eventually (gt_mem_nhds (abs_pos.mpr q))] with n g
  have e : κ n ≤ |h (ℓ⁻¹ • x)| := le_of_lt g
  change ψ n (h (ℓ⁻¹ • x)) = if 0 < h (ℓ⁻¹ • x) then (1:ℝ) else 0
  split
  next p => rw [abs_of_pos p] at e; exact j.right n _ e
  next p =>
    rw [abs_of_nonpos (le_of_not_gt p)] at e
    exact j.left n _ (le_neg.mpr e)

theorem sharp_limit (j : Stairs ψ κ N) (a : Cuts.Regular A)
    (p : Process D Y i P) (o : Only h A₀ U ℓ) (e : Edge A U ℓ)
    (a₀ : I) (ht : t ∈ I) :
    ∀ᵐ z ∂P, Tendsto (fun n => patchGap a₀ A₀ ℓ (gateAt (ψ n) h ℓ) (atScale h ℓ) z t)
      atTop (𝓝 (patchGap a₀ A₀ ℓ (heightSign (atScale h ℓ)) (atScale h ℓ) z t)) := by
  filter_upwards [avoid a p ht] with z v
  apply tendsto_const_nhds.congr'
  unfold patchGap
  by_cases m : trace ℓ z t ∈ A₀
  · have q : h (ℓ⁻¹ • (travel z t).2.1) ≠ 0 :=
      fun b => v ((e _).mpr (o _ (self_subset_cthickening _ m) b))
    filter_upwards [sharp_value j h ℓ _ q] with n f
    rw [ite_eq_left m,ite_eq_left m,Bin.gap,Bin.gap,f]
  exact Eventually.of_forall fun _ => by simp only [ite_eq_right m]

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
