/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortComparison

/-! # Passage from predictable finite grids to an integrable majorant -/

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

namespace Detector
variable {B E : Set Space} {u : Jet Phase} {g : Phase → ℝ} {n j : ℕ}

theorem majorant {g : ℕ → Kinetic.Book → ℕ} {f : ℕ → Kinetic.Book → ℝ} {C : ℝ}
    (h : ∀ n, Integrable (f n) P)
    (b : ∀ᶠ n in atTop, (∀ᵐ z ∂P, (g n z : ℝ) ≤ f n z) ∧ (∫ z, f n z ∂P) ≤ C) :
    ∃ H : Kinetic.Book → ℝ, Integrable H P ∧
      (∀ᵐ z ∂P, ∀ k : ℕ, (∀ᶠ n in atTop, k ≤ g n z) → (k : ℝ) ≤ H z) ∧
      (∫ z, H z ∂P) ≤ C := by
  let F := fun n z => ENNReal.ofReal (f n z)
  have m (n : ℕ) : AEMeasurable (F n) P := (h n).aemeasurable.ennreal_ofReal
  let V := fun n => (m n).mk (F n)
  have v (n : ℕ) : Measurable (V n) := (m n).measurable_mk
  have eq (n : ℕ) : F n =ᵐ[P] V n := (m n).ae_eq_mk
  let G := fun z => liminf (fun n => V n z) atTop
  have s : Measurable G := Measurable.liminf v
  have a : (∫⁻ z, G z ∂P) ≤ ENNReal.ofReal C := by
    refine (lintegral_liminf_le (u:=atTop) v).trans (liminf_le_of_le (h:=?_))
    intro d l
    obtain ⟨n,i,p,t⟩ := (l.and b).exists
    have x : 0 ≤ᵐ[P] f n := p.mono fun z e => (Nat.cast_nonneg _).trans e
    refine i.trans (le_trans ?_ (ENNReal.ofReal_le_ofReal t))
    rw [ofReal_integral_eq_lintegral_ofReal (h _) x]
    exact (lintegral_congr_ae (eq n).symm).le
  have e := (a.trans_lt ENNReal.ofReal_lt_top).ne
  have r := ae_lt_top s e
  refine ⟨_,integrable_toReal_of_lintegral_ne_top s.aemeasurable e,?_,?_⟩
  · have w : ∀ᵐ z ∂P, ∀ᶠ n in atTop, (g n z : ℝ) ≤ f n z := by
      obtain ⟨N,q⟩ := eventually_atTop.1 b
      have y : ∀ᵐ z ∂P, ∀ n ≥ N, (g n z : ℝ) ≤ f n z :=
        ae_all_iff.mpr fun n => ae_all_iff.mpr fun p => (q n p).1
      exact y.mono fun _ t => eventually_atTop.2 ⟨N,t⟩
    filter_upwards [r,w,ae_all_iff.mpr eq] with z j o k
    intro n p
    have l : ENNReal.ofReal n ≤ G z := by
      refine le_liminf_of_le (h:=?_)
      filter_upwards [o,p] with i q y
      rw [← k i]
      exact ENNReal.ofReal_le_ofReal ((Nat.cast_le.mpr y).trans q)
    exact (ENNReal.toReal_ofReal (Nat.cast_nonneg n)).symm.le.trans (ENNReal.toReal_mono j.ne l)
  obtain ⟨n,p,t⟩ := b.exists
  have y := (integral_nonneg_of_ae (p.mono fun _ u => (Nat.cast_nonneg _).trans u)).trans t
  rw [integral_toReal s.aemeasurable r]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top a).trans_eq (ENNReal.toReal_ofReal y)

end Detector
end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
