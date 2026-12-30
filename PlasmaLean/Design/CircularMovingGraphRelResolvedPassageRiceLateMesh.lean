/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateNext

/-! # Distinct long gaps occupy distinct clock windows -/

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

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Clock Gross.Cone
variable {D : Set Space}

namespace Orbit.Magnetic.Passage.Rice
open Gross.Tree Gross.Tree.Kinetic

variable {i : Fin 4} {P : Measure Book} {r : Measurement d}

namespace Encounter
variable {z : Book} {σ Δ t u ℓ : ℝ}

def mesh (Δ : ℝ) := Finset.range (⌊10/Δ⌋₊+1)

theorem tick (p : 0 < Δ) (h : t ∈ I) :
    ⌊t/Δ⌋₊ ∈ mesh Δ ∧ ⌊t/Δ⌋₊ * Δ ≤ t ∧ t < ⌊t/Δ⌋₊ * Δ + Δ := by
  have j := Nat.floor_le (div_nonneg h.1 p.le)
  have g := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one (t/Δ))
  rw [add_mul,one_mul] at g
  exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
    (div_le_div_of_nonneg_right h.2 p.le))), (le_div_iff₀ p).mp j,g⟩

theorem Good.cell (p : 0 < Δ) (h : Good A i z)
    (l : t ∈ late A σ Δ z) (b : u ∈ late A σ Δ z)
    (j : ⌊t/Δ⌋₊ = ⌊u/Δ⌋₊) : t = u := by
  have f := (h.mem_times.mp (Finset.mem_sdiff.mp l).1).1
  have g := (h.mem_times.mp (Finset.mem_sdiff.mp b).1).1
  obtain ⟨_,a,c⟩ := tick p f.1
  obtain ⟨_,d,e⟩ := tick p g.1
  rw [j] at a c
  rcases lt_trichotomy t u with r|r|r
  · linarith only [a,e,h.spaced l g r]
  · exact r
  · linarith only [c,d,h.spaced b f r]

theorem Good.charge (p : 0 < Δ) (h : Good A i z) (σ : ℝ) (R : Measure Book)
    {U : Set Space} (u : ∀ x ∈ frontier A, ℓ⁻¹ • x ∈ U) :
    ((late A σ Δ z).card : ℝ) ≤ Wait.debt R U ℓ Δ (mesh Δ) z := by
  let j : ℝ → ℕ := fun s => ⌊s/Δ⌋₊
  let F := late A σ Δ z
  have b : Set.InjOn j F := fun _ l _ k h₁ => h.cell p l k h₁
  let G (n : ℕ) := (toMeasurable R (Wait.seen U ℓ Δ (n*Δ))).indicator (fun _ => (1:ℝ)) z
  have c : F.image j ⊆ mesh Δ := by
    intro n q
    obtain ⟨t,l,rfl⟩ := Finset.mem_image.mp q
    exact (tick p (h.mem_times.mp (Finset.mem_sdiff.mp l).1).1.1).1
  have e : ∀ n ∈ F.image j, G n = 1 := by
    intro n q
    obtain ⟨t,l,rfl⟩ := Finset.mem_image.mp q
    have g := (h.mem_times.mp (Finset.mem_sdiff.mp l).1).1
    have i := h.interior _ g
    have w : z ∈ Wait.seen U ℓ Δ (j t*Δ) := by
      obtain ⟨_,a,b⟩ := tick p g.1
      refine ⟨t, ⟨Ioo_subset_Icc_self i.2,g.1⟩, ?_,u _ g.2⟩
      dsimp [j]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    exact indicator_of_mem (subset_toMeasurable R _ w) _
  have d : (∑ n ∈ F.image j, G n) ≤ ∑ n ∈ mesh Δ, G n :=
    Finset.sum_le_sum_of_subset_of_nonneg c (fun _ _ _ => indicator_nonneg (by simp) _)
  rw [Finset.sum_congr rfl e,Finset.sum_const,Finset.card_image_of_injOn b,
    nsmul_eq_mul,mul_one] at d
  exact d

end Encounter

end Orbit.Magnetic.Passage.Rice
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
