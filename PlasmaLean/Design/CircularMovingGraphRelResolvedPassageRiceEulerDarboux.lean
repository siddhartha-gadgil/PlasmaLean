/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerDyadic

/-! # Monotone lower sums for nonnegative marked passage readings -/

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

namespace Tally
variable {n j : ℕ} {a f : ℝ → ℝ}

def mass (σ : ℝ) (a : ℝ → ℝ) (n j : ℕ) :=
  max (σ * (a (instant (tick n j)) - a (instant (tick n (j+1))))) 0

def reading (σ : ℝ) (a f : ℝ → ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range (10*(n+1)), mass σ a n j * f (instant (tick n (j+1)))

def low (f : ℝ → ℝ) (n j : ℕ) := sInf (f '' step n j)

def lower (σ : ℝ) (a f : ℝ → ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range (10*(n+1)), mass σ a n j * low f n j

theorem mass_nonneg : 0 ≤ mass σ a n j := le_max_right _ _

theorem mass_le (h : j < 10*(n+1)) :
    mass σ a n j ≤ mass σ a (2*n+1) (2*j) + mass σ a (2*n+1) (2*j+1) := by
  have e := skip (n:=n) (j:=j+1) h
  rw [show 2*(j+1)=2*j+1+1 by omega] at e
  unfold mass
  rw [skip h.le,e]
  refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
  apply le_trans _ (add_le_add (le_max_left _ _) (le_max_left _ _))
  exact le_of_eq (by ring)

theorem low_le (b : ∀ t ∈ I, 0 ≤ f t) (h : j < 10*(n+1))
    {t : ℝ} (m : t ∈ step n j) : low f n j ≤ f t :=
  csInf_le ⟨0,by rintro _ ⟨s,k,rfl⟩; exact b _ (sub_interval h k)⟩ ⟨_,m,rfl⟩

theorem le_low (h : j < 10*(n+1)) {r : ℝ}
    (b : ∀ t ∈ step n j, r ≤ f t) : r ≤ low f n j := by
  apply le_csInf ((nonempty_Icc.mpr (order h)).image f)
  rintro _ ⟨s,k,rfl⟩
  exact b s k

theorem lower_mono (σ : ℝ) (a : ℝ → ℝ) (b : ∀ t ∈ I, 0 ≤ f t) :
    Monotone (fun n => lower σ a f (mesh n)) := by
  apply monotone_nat_of_le_succ
  intro n
  dsimp only [lower]
  rw [mesh_succ,show 10*(2*mesh n+1+1) = 2*(10*(mesh n+1)) by omega,pairs]
  apply Finset.sum_le_sum
  intro j r
  have h := Finset.mem_range.mp r
  apply le_trans (mul_le_mul_of_nonneg_right (mass_le h)
    (le_low h (fun _ m => b _ (sub_interval h m))))
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_low (by omega)
      (fun _ m => low_le b h ((halves h).1 m))) mass_nonneg)
    (mul_le_mul_of_nonneg_left (le_low (by omega)
      (fun _ m => low_le b h ((halves h).2 m))) mass_nonneg)

end Tally

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
