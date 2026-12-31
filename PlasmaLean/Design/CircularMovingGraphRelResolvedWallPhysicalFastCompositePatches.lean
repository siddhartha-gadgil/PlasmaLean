/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompositeActual
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueUniform

/-! # Rate of convergence of all off-collar count and heat readings -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Charged

theorem Controlled.near_rate (f : Controlled d L hi) (h : Chamber d L hi)
    (y : Isotropic d L hi Y) (mw : MeasurableSet W) :
    ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc 0 10, Near r Y t (min t η * B) := by
  obtain ⟨H,p,B,k,g⟩ := f.composite_rate h y
  refine ⟨H,p,B,k,?_⟩
  intro η u α a l K r t ht
  obtain ⟨F,b,z⟩ := g η u α a l r t ht
  have m : MeasurableSet (expand Λ W)ᶜ := (mw.preimage (by fun_prop)).compl
  refine ⟨F,(restrict_bound (m.preimage measurable_fst) b).congr ?_,z⟩
  filter_upwards with y
  by_cases i : y.1 ∈ expand Λ W
  · simp [i]
  simp [Set.indicator,spin_off d i,i]

def ReadingRate (r : Physical d L hi α s) (y : Zone v.a c 0.9) (η C : ℝ) :=
  ∀ {U : Set Space}, U ⊆ (expand Λ W)ᶜ → ∀ {t : ℝ}, t ∈ Icc (0:ℝ) 10 →
    |Stability.count v.a.p b.P r.cells U t - referenceRate x y Λ U t| ≤ min t η * C ∧
    |alphaRate v.a.p r.cells U t - referenceAlpha x y Λ U t| ≤ min t η * C

theorem ReadingRate.uniform {r : Physical d L hi α s} {C : ℝ}
    (a : ReadingRate r y η C) (p : 0 ≤ C) : Readings r y (η*C) :=
  ⟨fun {_} l {_} u => (a l u).1.trans (mul_le_mul_of_nonneg_right (min_le_right ..) p),
   fun {_} l {_} u => (a l u).2.trans (mul_le_mul_of_nonneg_right (min_le_right ..) p)⟩

/-- On arbitrary spatial cuts outside the actual launch correction,
both the event counter and the alpha deposition rate have error
linear in time near launch and inverse square root in scattering.
These cuts need no additional clearance for the ten-second interval. -/
theorem Controlled.reading_rate (f : Controlled d L hi) (h : Chamber d L hi)
    (g : Radials b y L hi) (mw : MeasurableSet W) :
    ∃ H > (0:ℝ), ∃ C > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ReadingRate r y η C := by
  obtain ⟨Y,j⟩ := h.limit
  obtain ⟨H,p,B,k,l⟩ := f.near_rate h j mw
  let A := responseCost b Λ L (Stability.cost (gate b hi) v.a.p b.P 1)
  let D := responseCost b Λ L (Stability.alphaCost (gate b hi) v.a.p)
  have a : 0 ≤ A := Real.sqrt_nonneg _
  have b' : 0 ≤ D := Real.sqrt_nonneg _
  refine ⟨H,p,B*(1+A+D),by positivity,?_⟩
  intro η u α n m K r U z t ht
  have c (X : ℝ) (v : X ≤ 1+A+D) : X * (min t η * B) ≤ min t η * (B*(1+A+D)) := by
    rw [mul_comm X,← mul_assoc (min t η)]
    exact mul_le_mul_of_nonneg_left v (mul_nonneg (le_min ht.1 u.1.le) k.le)
  have i := l η u α n m r t ht
  exact ⟨(i.events h j g mw ht z).trans (c A (by linarith only [b'])),
    (i.deposit h j g mw ht z).trans (c D (by linarith only [a]))⟩

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
