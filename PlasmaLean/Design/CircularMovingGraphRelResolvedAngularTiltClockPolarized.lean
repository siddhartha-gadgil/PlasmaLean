/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltClockTiming
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceRealized

/-! # Timing all electric polarizations without any lower rate threshold -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Sensor

/-- The total electric signal and all directional signals on larger
windows obey the stated relative tolerance on the same interval. -/
structure Agreement (d₀ : BalancedPulse b W S w Λ L F hi rate) {α : Fin 6 → ℝ}
    {d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}
    (r : Measurement d) (δ η a C : ℝ) : Prop where
  total : TimeBand (electricJoules d) (coefficient d₀ (α 0) (α 2)) η (1+α 0+α 2) a C
  windows : ∀ D : Set Space, MeasurableSet D → rim v w Λ δ ⊆ D → D ⊆ expand Λ v.W →
    ∀ e : Space, ‖e‖ = 1 →
    TimeBand (measuredJoules d D e r) (price D e (affine d₀ (α 0) (α 2))) η (1+α 0+α 2) a C

variable {a C η : ℝ} {m : ℝ → ℝ}

theorem Agreement.rim_band {r : Measurement dc} (h : Agreement d r δ η a C)
    {e : Space} (n : ‖e‖ = 1) :
    TimeBand (measuredJoules dc (rim v w Λ δ) e r)
      (price (rim v w Λ δ) e (affine d (α 0) (α 2))) η (1+α 0+α 2) a C :=
  h.windows _ (measurable_rim (d:=d) δ) Subset.rfl (rim_inside d δ) e n

/-- There is no lower threshold on the deuteron or electron rates.
The constant `U` can be one at high combined rate, irrespective of the
other four species. Else it only needs to bound all six multipliers
relative to the two active ones. The constants precede even this choice. -/
theorem Polarized.six_timing (h : Polarized d m C) (q : 0 < δ)
    (j : η ∈ Ioo (0:ℝ) 1) :
    ∃ R > (0:ℝ), ∃ a ∈ Ioc (0:ℝ) 1, ∃ B > (0:ℝ),
    ∀ ξ : Fin 6 → ℝ, (∀ i, 0 ≤ ξ i) →
    ∀ y : BalancedPulse b W S w Λ L F hi (fun i z => ξ i/z^3), ∀ r : Measurement y,
    ∀ U ≥ (1:ℝ), (R ≤ 1+ξ 0+ξ 2 ∨ ‖ξ‖ ≤ U*(1+ξ 0+ξ 2)) →
      Agreement d r δ η (a/U) B := by
  obtain ⟨R,o,u,g,z⟩ := joint_clock d (h.positive δ q) j.1 j.2
  refine ⟨R,o,u,g,lateBound (linearPrice b w Λ L) (m δ) η,?_,?_⟩
  · unfold lateBound
    positivity
  intro ξ p y r U v w
  obtain ⟨i,k⟩ := z ξ p y r U v w
  obtain ⟨a₁,a₂,_⟩ := h.bounds δ q _ Subset.rfl (Layer.axis 0) (Layer.unit_axis _)
    _ (p 0) _ (p 2)
  exact ⟨i (a₁.trans a₂),fun D h₁ l h₂ e n =>
    k D h₁ h₂ e n (h.bounds δ q D l e n _ (p 0) _ (p 2)).1⟩

/-- On every rate cone, uniform relative accuracy throughout an interval
of length `a/(1+α_D+α_e)`, with a pointwise converse at the same scale.
A bounded box is contained in such a cone. -/
theorem Polarized.cone_timing (h : Polarized d m C) (q : 0 < δ)
    (j : η ∈ Ioo (0:ℝ) 1) {U : ℝ} (g : 1 ≤ U) :
    ∃ a ∈ Ioc (0:ℝ) 1, ∃ B > (0:ℝ),
    ∀ ξ : Fin 6 → ℝ, (∀ i, 0 ≤ ξ i) → ‖ξ‖ ≤ U*(1+ξ 0+ξ 2) →
    ∀ y : BalancedPulse b W S w Λ L F hi (fun i z => ξ i/z^3), ∀ r : Measurement y,
      Agreement d r δ η a B := by
  obtain ⟨_,_,a,i,B,o,f⟩ := h.six_timing q j
  have v := zero_lt_one.trans_le g
  exact ⟨a/U,⟨div_pos i.1 v,(div_le_one v).mpr (i.2.trans g)⟩,B,o,
    fun ξ p k y r => f ξ p y r U g (Or.inr k)⟩

end Sensor

end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
