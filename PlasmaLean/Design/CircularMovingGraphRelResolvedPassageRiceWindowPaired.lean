/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceWindowReady

/-! # Uniform lower bounds for visitors in interior bins on both marked tori -/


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

theorem ReadyAt.weaken {a δ' : ℝ} (h : ReadyAt b W U w Λ E δ)
    (f : a ≤ E) (g : δ' ≤ δ) : ReadyAt b W U w Λ a δ' := by
  intro L F K C A D S y hi α d r Q m obs laws p i c hc Δ hΔ rapid
  have u := h m obs laws p i c ⟨hc.1,hc.2.trans (add_le_add_right g _)⟩
    Δ ⟨hΔ.1,hΔ.2.trans g⟩ rapid
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right f (sq_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) u

structure Paired (b : Family J x (Spatial.chargeUnit ε) M 10) (W : Set Space)
    (w Λ L₀ δ : ℝ) : Prop where
  inner : ReadyAt b W (firstMark v) w Λ L₀ δ
  outer : ReadyAt b W (secondMark v) w Λ L₀ δ

/-- A uniform positive constant and a common interval of admissible bin centres.
Both precede the length threshold, rates, phase densities and path laws. -/
theorem paired_bins (v : Device τ β) :
    ∃ δ₀ > (0:ℝ), ∀ W ⊆ thickening δ₀ (faces v), ∀ ε > (0:ℝ),
    ∀ {c M : ℝ} {x : Zone v.a c 1} {u : Traces v} {J : Gaps u},
    ∀ b : Family J x (Spatial.chargeUnit ε) M 10,
    ∃ L > (0:ℝ), ∃ δ ∈ Ioc (0:ℝ) 1, ∀ w : ℝ, ∀ᶠ Λ in atTop, Paired b W w Λ L δ := by
  obtain ⟨δ₀,p,m⟩ := Passage.surfaces v
  refine ⟨δ₀,p,?_⟩
  intro W h ε e c M x u J b
  obtain ⟨k,k',_,_,a,f,⟨r₀⟩,⟨r₁⟩⟩ := m W h ε e
  obtain ⟨L,p,δ,q,l⟩ := ready r₀ a b
  obtain ⟨L',p',δ',q',l'⟩ := ready r₁ f b
  refine ⟨min L L',lt_min p p',min δ δ',⟨lt_min q.1 q'.1,(min_le_left _ _).trans q.2⟩,?_⟩
  intro w
  filter_upwards [l w,l' w] with Λ z z'
  exact ⟨z.weaken (min_le_left _ _) (min_le_left _ _),
    z'.weaken (min_le_right _ _) (min_le_right _ _)⟩

end IntervalTest
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
