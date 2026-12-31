/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftOrderUniform

/-! # Both marked tori with a common estimate at the species scale -/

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

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion

namespace Shift
variable {U D : Set Space} {i : Fin 4} {P E : Measure Book} {δ l A C : ℝ}
    {Q : Fin 4 → Measure Book}

open WallDiffusion.Touch Fast
variable {G V J₀ : Set Space} {s t n R σ : ℝ}

def Both (r : Physical d L hi α K) (i : Fin 4) (a A t : ℝ) :=
  Visit r (expand (SI.light * Λ) (firstMark v)) i a A t ∧
  Visit r (expand (SI.light * Λ) (secondMark v)) i a A t

/-- A single reference clearance suffices for both marked tori,
before selecting the physical scale or the charged scattering. -/
theorem mark_order (v : Device τ β) :
    ∃ ρ > (0:ℝ), ∀ W ⊆ thickening ρ (faces v),
    ∀ {c ε M w Λ L F K : ℝ} {x : Zone v.a c 1} {y : Zone v.a c 0.9}
      {u : Traces v} {J : Gaps u} {b : Family J x (Spatial.chargeUnit ε) M 10}
      {S : ℝ → Ray.MatrixField} {d : Loaded b W S w Λ} {hi : Rel.Collision.A + 7000 ≤ F},
    Charged.Controlled d L hi → Chamber d L hi → Covers b y → L ≤ F →
    MeasurableSet W → 0 ≤ K →
    ∃ a > (0:ℝ), ∃ A > (0:ℝ), ∃ H > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / t ≤ α i) →
    ∀ (r : Physical d L hi α K) (i : Fin 4), α i.castSucc.castSucc = 1 / t ^ 2 →
      Both r i a A t := by
  obtain ⟨ρ,p,w⟩ := local_marks v
  refine ⟨ρ,p,?_⟩
  intro W u c ε M w₀ Λ L F K x y t J b S d hi c₀ h cover f mw k
  obtain ⟨⟨j⟩,⟨j'⟩⟩ := w W u b d.length
  obtain ⟨m,m'⟩ := Skin.marks v (mul_pos light_pos d.length)
  obtain ⟨a,g,A,z,H,n,l⟩ := local_uniform j m c₀ h cover f mw k
  obtain ⟨a',g',A',z',H',n',l'⟩ := local_uniform j' m' c₀ h cover f mw k
  refine ⟨min a a',lt_min g g',max A A',lt_max_of_lt_left z,max H H',
    lt_max_of_lt_left n,?_⟩
  filter_upwards [l,l',eventually_mem_nhdsWithin] with s o o' e
  change 0 < s at e
  intro α v b r i h
  exact ⟨(o α v (fun i u =>
    (div_le_div_of_nonneg_right (le_max_left ..) e.le).trans (b i u)) r i h).mono
      e.le (min_le_left ..) (le_max_left ..),
    (o' α v (fun i u =>
    (div_le_div_of_nonneg_right (le_max_right ..) e.le).trans (b i u)) r i h).mono
      e.le (min_le_right ..) (le_max_right ..)⟩

end Shift

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
