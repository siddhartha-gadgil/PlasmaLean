/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlipCharge

/-! # One-sided lower detector estimate at every fixed time bin -/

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

variable {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {N L₀ : ℝ}

theorem oriented_bin (j : d.Preserved y r.cells) (reg : Cuts.Regular D)
    (p : Process D r.system i P) (a : Cuts.Regular A) (o : IsOpen A)
    (k : Bornology.IsBounded A) (q : closure A ⊆ protectedSI v W w Λ) (u : |σ| = 1)
    (m : MeasurableSet A₀) (l : 0 < ℓ) (e : Aligned h A₀ A ℓ) (c : ContDiff ℝ ∞ h)
    (g : Only h A₀ U ℓ) (edge : Edge A U ℓ) (local₀ : Local u₀ A₀ ℓ)
    (test : u₀ ∈ tests r.system i)
    (ab : a₀ ≤ b₀) (pd : 0 < Δ) (nc : 0 ≤ C)
    (w : ∀ᵐ z ∂P, Throughout z (fun x => |u₀.1 x| ≤ C ∧ |u₀.2.1 x| ≤ C/Δ))
    (st : Stairs ψ κ N)
    (low : ∀ᶠ n in atTop, L₀ ≤ ∫ z in Bin.slice a₀ b₀, flow i (gateAt (ψ n) h ℓ) u₀ z
      ∂Kinetic.occupied D r.system i 0 10) :
    L₀ ≤ 2*C * switchPrice P A σ a₀ b₀ Δ := by
  have := p.finite
  have r : ContDiff ℝ ∞ (atScale h ℓ) := c.comp (contDiff_id.const_smul _)
  have r₁ (n : ℕ) : ContDiff ℝ ∞ (gateAt (ψ n) h ℓ) := (st.regular n).comp r
  have r₂ (n : ℕ) (x) : gateAt (ψ n) h ℓ x ∈ Icc (0:ℝ) 1 := st.covers n _
  have b := bill_limit_at C Δ (fun n => watch_gap a₀ m ℓ (r₁ n).continuous.measurable
    (r₂ n) r.continuous.measurable) ab
    (fun t ht => sharp_limit st a p g edge a₀ (Bin.between ht))
  refine le_trans (ge_of_tendsto b ?_) (bill_price j reg p a o k q u m l e c.continuous ab pd nc)
  filter_upwards [low] with n d
  exact d.trans (average_price reg p m local₀ ab test r.continuous (r₁ n) (r₂ n) pd nc w)

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
