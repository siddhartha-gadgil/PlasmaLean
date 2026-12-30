/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerRead

/-! # A measurable marked directional count along material trajectories -/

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
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
  {g : Kinetic.State → ℝ} {U : Transition.Jet Kinetic.State}

/-- Every grid sign change contributes the mark at its right endpoint.
The reading uses the actual stopped phase path, including its clock. -/
def grid (A : Set Space) (σ : ℝ) (g : Kinetic.State → ℝ) (n : ℕ) (z : Kinetic.Book) :=
  reading σ (side A z) (fun t => g (travel z t)) n

/-- The limsup is an ordinary limit almost surely for any bounded
continuous mark when the gross count has finite expectation. -/
def marked (A : Set Space) (σ : ℝ) (g : Kinetic.State → ℝ) (z : Kinetic.Book) :=
  limsup (fun n => grid A σ g (mesh n) z) atTop

def total (A : Set Space) (σ : ℝ) (z : Kinetic.Book) := (passages A σ z).toReal

structure Budget (A : Set Space) (σ : ℝ) (P : Measure Kinetic.Book) : Prop where
  measurable : MeasurableSet A
  finite : (∫⁻ z, passages A σ z ∂P) ≠ ⊤

theorem grid_meas (m : MeasurableSet A) (c : Continuous g) (σ : ℝ) (n : ℕ) :
    Measurable (grid A σ g n) := by
  unfold grid reading mass
  apply Finset.measurable_sum
  intro j _
  exact ((measurable_const.mul ((side_meas m _).sub (side_meas m _))).max
    measurable_const).mul (c.measurable.comp (recovered_meas.comp measurable_prodMk_right))

theorem marked_meas (m : MeasurableSet A) (c : Continuous g) (σ : ℝ) :
    Measurable (marked A σ g) := Measurable.limsup fun n => grid_meas m c σ (mesh n)

theorem Budget.total_int (a : Budget A σ P) : Integrable (total A σ) P :=
  integrable_toReal_of_lintegral_ne_top (Rice.measurable a.measurable σ).aemeasurable a.finite

theorem Budget.bounded (a : Budget A σ P) :
    ∀ᵐ z ∂P, ∀ n, changes σ (side A z) n ≤ total A σ z := by
  filter_upwards [ae_lt_top (Rice.measurable a.measurable σ) a.finite] with z h
  intro n
  have r := ENNReal.toReal_mono h.ne (le_iSup
    (fun k => ENNReal.ofReal (changes σ (side A z) k)) n)
  have e : 0 ≤ changes σ (side A z) n := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  rw [ENNReal.toReal_ofReal e] at r
  exact r

/-- Pointwise convergence follows from continuity of each path and
finite directional variation. No moment assumption on the crossing
times and no bound on their separations are needed. -/
theorem Budget.limit (a : Budget A σ P) (p : Process D Y i P)
    (c : Continuous g) (k : ∀ s ∈ chamber D Y i 0 10, g s ∈ Icc (0:ℝ) 1) :
    ∀ᵐ z ∂P, Tendsto (fun n => grid A σ g (mesh n) z) atTop (𝓝 (marked A σ g z)) := by
  filter_upwards [a.bounded,p.histories] with z h b
  have v (t : ℝ) (u : t ∈ I) : g (travel z t) ∈ Icc (0:ℝ) 1 := k _ (b.2.2.2.2.2.1 t u)
  obtain ⟨_,l⟩ := read_limit (c.comp_continuousOn b.1) v ENNReal.toReal_nonneg h
  exact (show marked A σ g z = _ from l.limsup_eq).symm ▸ l

end Tally

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
