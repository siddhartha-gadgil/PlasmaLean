/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftTargets

/-! # Thermal first contacts with both launch tori and both plasma faces -/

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

open Fast Fast.Charged

/-- The four surfaces here stay at their initial positions. The result
includes closed parts selected after the evolution. Each record is
charged only at first contact with the chosen set. -/
theorem four_surfaces (b : Family J x (Spatial.chargeUnit ε) M 10) (cover : Covers b y)
    (pw : 0 < w) :
    ∃ L₀ > b.Q + 2, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A + 7000 ≤ F,
    ∀ {Λ : ℝ} {W : Set Space} {S : ℝ → Ray.MatrixField} (d : Loaded b W S w Λ),
    Bornology.IsBounded W → MeasurableSet W → Surplus d y → WeightedReserve d →
    ∀ δ > (0 : ℝ), ∀ l ≥ (4 : ℝ), 240 * WallBirth.bound b.P ≤ l →
    ∃ K ≥ (0 : ℝ), ∃ H > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ η ∈ Ioc (0 : ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    (∀ i, i ≠ 5 → H / η ^ 2 ≤ α i) →
    ∃ r : Physical d L hi α K, Funded r ∧ Gaussian r δ l η ∧
      ∀ Q : Fin 4 → Measure Book, (∀ i, Process (domain b.R Λ) r.system i (Q i)) →
        Readings Q (targets v Λ) (count x J ε w Λ S) L (C * η) ∧
        ∀ U ⊆ targets v Λ, IsClosed U →
          Readings Q U (count x J ε w Λ S) L (C * η) := by
  obtain ⟨L₀,o,h⟩ := quantitative_transport b cover pw
  refine ⟨L₀,o,?_⟩
  intro L z F f hi Λ W S d bw mw p q δ n l a m
  obtain ⟨_,_,K,k,H,hw,_,_,_,_,_,_,_,_,_,_,_,_,t⟩ :=
    h L z F f hi d bw mw p q δ n l a m
  obtain ⟨u,j,A,_,s⟩ := target_scale v d.length
  let C := price b S w Λ L u A
  refine ⟨K,k,max H (Threshold ε K L u l),lt_max_of_lt_left hw,max 1 C,
    lt_max_of_lt_left zero_lt_one,?_⟩
  intro η e α g m
  obtain ⟨r,p,z₀,_⟩ := t η e α g
    (fun i h => (div_le_div_of_nonneg_right (le_max_left ..) (sq_nonneg η)).trans (m i h))
  refine ⟨r,p,z₀,?_⟩
  intro Q y
  have k₁ := survey r (by linarith only [o,z]) k j e.1 a
    (fun i h => (div_le_div_of_nonneg_right (le_max_right ..) (sq_nonneg η)).trans (m i h))
  have m₀ : C * η ≤ max 1 C * η := mul_le_mul_of_nonneg_right (le_max_right ..) e.1.le
  have up {U} (g : Readings Q U (count x J ε w Λ S) L (C * η)) :
      Readings Q U (count x J ε w Λ S) L (max 1 C * η) :=
    ⟨g.1.trans m₀,g.2.trans (mul_le_mul_of_nonneg_left m₀
      (mul_nonneg (by norm_num [Fusion.keV]) (Physical.positive_cap b
        (by linarith only [o,z] : b.Q ≤ L)).le))⟩
  obtain ⟨g,b⟩ := k₁.on_targets s y
  exact ⟨up g,fun _ t p => up (b _ t p)⟩

end Shift

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
