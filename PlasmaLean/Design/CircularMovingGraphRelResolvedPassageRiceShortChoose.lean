/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortPhysical

/-! # One short-delay coefficient for four species and two orientations -/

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

variable {k : Preparation} {j : Chart A X} {ξ : Zone k c 1} {δ η : ℝ}

open Detector
variable {B : Space → Space} {κ : Collar B} {U : Set Space} {N C H K : ℝ}

private theorem fraction {η : ℝ} (h : 0 < η) (u : ℝ) :
    ∃ a > (0:ℝ), a ≤ 1 ∧ a * u ≤ η / 2 := by
  have q : 0 < 1 + |u| := by positivity
  let a := min 1 (η/2/(1+|u|))
  have p : 0 < a := lt_min one_pos (by positivity)
  refine ⟨a,p,min_le_left _ _,?_⟩
  have l : a ≤ η / 2 / (1+|u|) := min_le_right _ _
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith [le_abs_self u] : u ≤ 1 + |u|) p.le)
    ((le_div_iff₀ q).mp l)

def Calibrated (j : Chart A X) (g : Guard A κ) (ξ : Zone k c 1)
    (i : Fin 4) (η a ℓ : ℝ) : Prop :=
  ∃ δ > (0:ℝ), ∃ o : Screen j ξ i δ, ∃ b : Budget o g.H,
    SI.light ≤ ℓ * o.r ∧ δ * mass X ξ i + a * b.price g.C ≤ η

theorem Calibrated.reduce {g : Guard A κ} {a a' : ℝ}
    (h : Calibrated j g ξ i η a ℓ) (l : a' ≤ a) : Calibrated j g ξ i η a' ℓ := by
  obtain ⟨δ,p,o,b,e,y⟩ := h
  exact ⟨δ,p,o,b,e,(add_le_add le_rfl
    (mul_le_mul_of_nonneg_right l (b.price_pos g.volume_pos))).trans y⟩

theorem calibrate (j : Chart A X) (g : Guard A κ) (ξ : Zone k c 1) (i : Fin 4)
    (e : 0 < η) : ∃ a > (0:ℝ), a ≤ 1 ∧ ∀ᶠ ℓ in atTop, Calibrated j g ξ i η a ℓ := by
  obtain ⟨δ,p,_,c⟩ := fraction e (mass X ξ i)
  obtain ⟨o⟩ := screen j ξ i p
  obtain ⟨b⟩ := o.budget g.field_pos
  obtain ⟨a,q,l,w⟩ := fraction e (b.price g.C)
  refine ⟨a,q,l,?_⟩
  filter_upwards [eventually_ge_atTop (SI.light / o.r)] with ℓ h
  exact ⟨δ,p,o,b,(div_le_iff₀ o.pos).mp h,by linarith⟩

theorem common (j : Chart A X) (g : Guard A κ) (ξ : Zone k c 1)
    (e : 0 < η) : ∃ a > (0:ℝ), a ≤ 1 ∧
      ∀ᶠ ℓ in atTop, ∀ i, Calibrated j g ξ i η a ℓ := by
  choose a p w k using fun i => calibrate j g ξ i e
  obtain ⟨n,_,q⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  refine ⟨a n,p n,w n,?_⟩
  rw [Filter.eventually_all]
  intro i
  exact (k i).mono fun _ h => h.reduce (q i (Finset.mem_univ _))

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
