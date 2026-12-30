/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortTube

/-! # A bound uniform over field histories and over the angular rates -/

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

/-- A measured track law has all the kinematic and weighted identities
needed to apply the local drop estimate. -/
structure Sample (j : Chart A X) (ξ : Zone k c 1) (i : Fin 4) (P : Measure Kinetic.Book) :
    Prop where
  good : ∀ᵐ z ∂P, Good A i z
  signs : ∀ σ : ℝ, |σ| = 1 → Formula j ξ i σ P
  smooth : ∀ σ : ℝ, |σ| = 1 → ∀ g, Continuous g → Reads j ξ i σ P g

def Budget.price {o : Screen j ξ i δ} {H : ℝ} (b : Budget o H) (C : ℝ) :=
  (∑ z ∈ o.points, b.C z) * (C * Occupation.amount ξ i 0)

theorem Budget.price_pos {o : Screen j ξ i δ} {H : ℝ} (b : Budget o H) (c : 0 < C) :
    0 ≤ b.price C :=
  mul_nonneg (Finset.sum_nonneg fun _ m => (b.pos _ m).le)
    (mul_nonneg c.le (Occupation.amount_nonneg _ _ _))

theorem Budget.uniform {o : Screen j x i δ} {H : ℝ} (m : Budget o H) (l : 0 < δ)
    {r : Measurement d} (h : d.Preserved y r.cells) (reg : Cuts.Regular D)
    (p : 0 < ℓ) (q : 0 < Δ) (s : |σ| = 1) (e : SI.light * Δ ≤ ℓ * o.r)
    (a : 1 ≤ α i.castSucc.castSucc)
    (f : Process D r.system i P) (u : Sample (j.scale p) x i P)
    (w : Protected (wide (Gross.region A ℓ) Δ) r.system v W w Λ H)
    (g : volume.real (wide (Gross.region A ℓ) Δ ∩ D) ≤ C * Δ * ℓ^2) :
    ∃ H : Kinetic.Book → ℝ, Integrable H P ∧
      (∀ᵐ z ∂P, ((quick (Gross.region A ℓ) σ Δ z).card : ℝ) ≤ H z) ∧
      (∫ z, H z ∂P) ≤
        (δ * mass X x i + α i.castSucc.castSucc * Δ * m.price C) * ℓ^2 := by
  obtain ⟨z,k,b,d⟩ := o.estimate p q l s e reg f u.good (u.smooth _ s)
    (u.signs _ (by simpa using s))
  have t := m.sum h reg w.1 w.2 a
  have d₀ : 0 ≤ α i.castSucc.castSucc * ∑ z ∈ o.points, m.C z :=
    mul_nonneg (zero_le_one.trans a) (Finset.sum_nonneg fun _ i => (m.pos _ i).le)
  refine ⟨z,k,b,(d.trans (add_le_add le_rfl (t.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g
      (Occupation.amount_nonneg x i 0)) d₀)))).trans_eq ?_⟩
  unfold Budget.price
  ring

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
