/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceInteriorAdequate

/-! # Simultaneous visitor lower bounds for all interior bins from one second on -/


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

variable {B : Space → Space} {k : Collar B} {U V : Set Space} {r₀ : Patch k U}
    {t : ℝ} {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {N : ℝ}

variable {P : Measure Book} {K C E Y : ℝ} {r : Measurement d}
open Gross.Tree Gross.Transition
namespace IntervalTest
variable {Δ δ s : ℝ}
namespace Interior
variable {a₀ : Preparation}

def ReadyAt (b : Family J x (Spatial.chargeUnit ε) M 10) (W U : Set Space)
    (w Λ L₀ : ℝ) :=
  ∀ {L F K C : ℝ} {A D : Set Space} {S : ℝ → Ray.MatrixField}
    {y : Zone v.a c 0.9} {hi : Rel.Collision.A+7000 ≤ F} {α : Fin 6 → ℝ}
    {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
    {r : Measurement d} {Q : Fin 4 → Measure Book},
    Measured r y K C → ObservationDomain v W w Λ A D →
    (∀ i, Kinetic.Dynamics D r.system i (Q i)) → (∀ i, 0 ≤ α i) →
    ∀ i : Fin 4, ∀ s : ℝ, 1 ≤ s → ∀ Δ ∈ Ioc (0:ℝ) 1, s+Δ ≤ 10 →
      1 ≤ α i.castSucc.castSucc * Δ →
      L₀ * (SI.light*Λ)^2 * Real.sqrt Δ / Real.sqrt (α i.castSucc.castSucc) ≤
        (Q i).real (Rice.Wait.seen U (SI.light*Λ) Δ s)

theorem ready (r₀ : Patch k U) {M₀ : ℝ} (s : Surface k v ε W U M₀)
    (b : Family J x (Spatial.chargeUnit ε) M 10) :
    ∃ L₀ > (0:ℝ), ∀ w : ℝ, ∀ᶠ Λ in atTop, ReadyAt b W U w Λ L₀ := by
  choose L pos a using adequate r₀ s.smooth s.geom x W
  obtain ⟨j,_,small⟩ := Finset.exists_min_image Finset.univ L Finset.univ_nonempty
  refine ⟨L j,pos j,?_⟩
  intro w
  have m : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  filter_upwards [s.safe w,m.eventually (eventually_ge_atTop 1),r₀.only] with Λ o l tag
  intro L F K C A D S y hi α u r Q h obs paths _ i c hc Δ hΔ last rapid
  have lo := a i h obs o (paths i).toProcess l tag c hc Δ hΔ last rapid
  refine le_trans ?_ lo
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (small i (Finset.mem_univ _)) (sq_nonneg _))
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)


theorem ReadyAt.weaken {a : ℝ} (h : ReadyAt b W U w Λ E)
    (f : a ≤ E) : ReadyAt b W U w Λ a := by
  intro L F K C A D S y hi α d r Q m obs laws p i c hc Δ hΔ last rapid
  have u := h m obs laws p i c hc Δ hΔ last rapid
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right f (sq_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) u

structure Paired (b : Family J x (Spatial.chargeUnit ε) M 10) (W : Set Space)
    (w Λ L₀ : ℝ) : Prop where
  inner : ReadyAt b W (firstMark v) w Λ L₀
  outer : ReadyAt b W (secondMark v) w Λ L₀

/-- The same coefficient works in every closed bin of half-width at most one
second whose centre is at least one second into the pulse. -/
theorem paired_bins (v : Device τ β) :
    ∃ δ₀ > (0:ℝ), ∀ W ⊆ thickening δ₀ (faces v), ∀ ε > (0:ℝ),
    ∀ {c M : ℝ} {x : Zone v.a c 1} {u : Traces v} {J : Gaps u},
    ∀ b : Family J x (Spatial.chargeUnit ε) M 10,
    ∃ L > (0:ℝ), ∀ w : ℝ, ∀ᶠ Λ in atTop, Paired b W w Λ L := by
  obtain ⟨δ₀,p,m⟩ := Passage.surfaces v
  refine ⟨δ₀,p,?_⟩
  intro W h ε e c M x u J b
  obtain ⟨k,k',_,_,a,f,⟨r₀⟩,⟨r₁⟩⟩ := m W h ε e
  obtain ⟨L,p,l⟩ := ready r₀ a b
  obtain ⟨L',p',l'⟩ := ready r₁ f b
  refine ⟨min L L',lt_min p p',?_⟩
  intro w
  filter_upwards [l w,l' w] with Λ z z'
  exact ⟨z.weaken (min_le_left _ _),
    z'.weaken (min_le_right _ _)⟩

end Interior
end IntervalTest
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
