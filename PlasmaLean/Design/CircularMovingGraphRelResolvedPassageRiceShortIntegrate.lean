/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortForce
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOccupationReal

/-! # The integrated velocity charge of a protected spatial band -/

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

theorem charge_bound {r : Measurement d} {U : Set Space} {p : ℝ} (j : 0 < p) (a : Space)
    (h : d.Preserved y r.cells) (reg : Cuts.Regular D) (m : MeasurableSet U)
    (q : U ⊆ protectedSI v W w Λ) {H : ℝ}
    (f : ∀ s : Phase, s.2.1 ∈ U → |(sensor r.system i j a).2.1 s| ≤ H) :
    (∫ s, Detector.cost U (sensor r.system i j a).2.1 s ∂Kinetic.occupied D r.system i 0 10)
      ≤ H * (volume.real (U ∩ D) * Occupation.amount x i 0) := by
  have b := cost_int m (Maximal.regularity reg (sensor_mem r.system i j a)).2.2
  have g := Occupation.integrable_power r h reg m q i (n:=0) (by decide)
  rw [← Occupation.integral_power r h reg m q i (n:=0) (by decide),← integral_const_mul]
  refine integral_mono b (g.const_mul H) ?_
  intro z
  dsimp only [Detector.cost,Occupation.display]
  by_cases v : z.2.1 ∈ U
  · rw [indicator_of_mem v,ite_eq_left v]
    simpa only [Occupation.power,pow_zero,inv_one,mul_one] using f z v
  rw [indicator_of_notMem v,ite_eq_right v,mul_zero]

structure Budget (o : Screen j ξ i δ) (B : ℝ) where
  C : Space → ℝ
  pos : ∀ y ∈ o.points, 0 < C y
  control : ∀ y ∈ o.points, ∀ (t : ℝ), 1 ≤ t → ∀ (W : Set Space)
      (Y : SI.System W) (z : Phase), Y.E z.1 z.2.1 = 0 → ‖Y.B z.1 z.2.1‖ ≤ B →
      Y.ν i ‖z.2.2‖ = t / ‖z.2.2‖^3 → |(sensor Y i o.pos y).2.1 z| ≤ t * C y

theorem Screen.budget (o : Screen j ξ i δ) {B : ℝ} (m : 0 ≤ B) : Nonempty (Budget o B) := by
  have h (y) (v : y ∈ o.points) := drift_bound o.pos (o.safe y v) i m
  choose! C p f using h
  exact ⟨⟨C,p,f⟩⟩

theorem Budget.sum {o : Screen j x i δ} {B : ℝ} (k : Budget o B)
    {r : Measurement d} (h : d.Preserved y r.cells) (reg : Cuts.Regular D)
    (q : wide (Gross.region A ℓ) Δ ⊆ protectedSI v W w Λ)
    (f : ∀ t : ℝ, ∀ z ∈ wide (Gross.region A ℓ) Δ, r.system.E t z = 0 ∧ ‖r.system.B t z‖ ≤ B)
    (a : 1 ≤ α i.castSucc.castSucc) :
    (∑ z ∈ o.points, o.charge r.system D ℓ Δ z) ≤
      α i.castSucc.castSucc * (∑ z ∈ o.points, k.C z) *
        (volume.real (wide (Gross.region A ℓ) Δ ∩ D) * Occupation.amount x i 0) := by
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun z g => charge_bound o.pos z h reg
    isOpen_thickening.measurableSet q ?_
  intro s v
  exact k.control z g _ a _ r.system s (f s.1 _ v).1 (f s.1 _ v).2 (congrFun (r.rate_eq i) _)

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
