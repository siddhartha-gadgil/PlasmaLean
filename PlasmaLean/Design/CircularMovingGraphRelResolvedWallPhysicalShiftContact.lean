/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftSurface

/-! # Counts and first kinetic energy at unseparated surfaces -/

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

def price (b : Family J x (Spatial.chargeUnit ε) M 10)
    (S : ℝ → Ray.MatrixField) (w Λ L δ A : ℝ) :=
  24 * densityPrice b S w Λ L δ A / count x J ε w Λ S

/-- One constant for all surfaces satisfying the stated tube bound.
Both arrivals and energy are normalized by initial electron count. -/
theorem surface (r : Physical d L hi α K) (a : b.Q ≤ L) (o : Cuts.Regular D)
    (q : ∀ i, Process D r.system i (Q i)) (m : ∀ i, Cohorts (Q i) δ l η)
    (p : 0 < δ) (f : 4 ≤ l) (z : 0 < η) (j : Tube δ A U) :
    impact Q U (count x J ε w Λ S) ≤ price b S w Λ L δ A * η ∧
    (IsClosed U → WallArrival.specific Q U (count x J ε w Λ S) ≤
      Fusion.keV * L * (price b S w Λ L δ A * η)) := by
  suffices k : impact Q U (count x J ε w Λ S) ≤ price b S w Λ L δ A * η by
    exact ⟨k,fun c => (r.carried a o q c).trans (mul_le_mul_of_nonneg_left k
      (mul_nonneg (by norm_num [Fusion.keV]) (Physical.positive_cap b a).le))⟩
  rw [impact,price,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ r.count_pos.le
  have w (i : Fin 4) : arrivals (Q i) U ≤ 6 * densityPrice b S w Λ L δ A * η := by
    have := (q i).finite
    exact WallDiffusion.inside z p f (m i) (tight r o (q i) (q 2) p j)
  refine (Finset.sum_le_sum fun i _ => w i).trans_eq ?_
  rw [Fin.sum_univ_four]
  ring

/-- Transport relative to birth. The same four laws give the estimate for
every internal target, including a union chosen after the solution. -/
def Survey (r : Physical d L hi α K) (δ l η : ℝ) :=
  ∀ Q : Fin 4 → Measure Book,
    (∀ i, Process (domain b.R Λ) r.system i (Q i)) →
    (∀ i, Cohorts (Q i) δ l η) ∧
    ∀ A : ℝ, ∀ U : Set Space, Tube δ A U →
      impact Q U (count x J ε w Λ S) ≤ price b S w Λ L δ A * η ∧
      (IsClosed U → WallArrival.specific Q U (count x J ε w Λ S) ≤
        Fusion.keV * L * (price b S w Λ L δ A * η))

theorem survey (r : Physical d L hi α K) (a : b.Q ≤ L) (k : 0 ≤ K) (h : 0 < δ)
    (u : 0 < η) (j : 4 ≤ l) (z : ∀ i, i ≠ 5 → Threshold ε K L δ l / η ^ 2 ≤ α i) :
    Survey r δ l η := by
  intro Q q
  have g (i : Fin 4) := cohorts r a k (regular ..) (q i) h u
    (by linarith only [j] : 1 ≤ l)
    (fun _ e => guard (Physical.positive_cap b a) k h u (by linarith only [j] : 0 ≤ l) z e)
  exact ⟨g,fun _ _ t => surface r a (regular ..) q g h j u t⟩

end Shift

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
