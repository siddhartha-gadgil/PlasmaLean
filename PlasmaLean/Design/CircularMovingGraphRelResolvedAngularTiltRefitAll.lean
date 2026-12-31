/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRefitBand

/-! # Global and cold-window refitting bounds on one measured launch -/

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


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

namespace Relaxation

namespace Refit

variable (d : BalancedPulse b W S w Λ L F hi rate)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H}
variable {Y₀ : ℝ → ℝ} {H₀ η U k z₀ ρ C : ℝ}
open Sensor

open Exposure

variable {m : ℝ}

def Price (b : Family J x (chargeUnit ε) M 10) (w Λ L m η : ℝ) :=
  lateBound (linearPrice b w Λ L) (m/(1+η)) η

theorem price_pos (b : Family J x (chargeUnit ε) M 10) (w Λ L m η : ℝ) :
    0 < Price b w Λ L m η := by unfold Price lateBound; positivity

theorem observed (r : Measurement dc)
    (i : 0 < m) (a : 0 < η) (a' : η < 1) (p : ∀ i, 0 ≤ α i)
    (b₀ : MeasurableSet D) (j : D ⊆ expand Λ v.W) {e : Space} (n : ‖e‖ = 1)
    {s A₀ B₀ : ℝ}
    (c : m*(1+α 0+α 2)^2 ≤ Sensor.price D e (affine d (α 0) (α 2)))
    (g : TimeBand (measuredJoules dc D e r) (Sensor.price D e (affine d (α 0) (α 2))) η
      (1+α 0+α 2) (A₀*(1+α 0+α 2)/s) B₀) :
    Band (measuredJoules dc D e r) (Sensor.price D e (affine d (α 0) (α 2)))
      η (1+α 0+α 2) s A₀ (Price b w Λ L m η) := by
  have h : 0 < 1+α 0+α 2 := by linarith only [p 0,p 2]
  refine build d i a a' h c ?_ (window_readout d r b₀ j n) (window_limit d r p b₀ j e) g
  intro t ht
  rw [measured_eq dc D e r b₀ j ht]
  exact (joules_le dc D e n t).trans (electric_linear r ht)

/-- The same constants work for all readings at all nonnegative rates.
The upper estimate even permits a separate fit to just the release and
the endpoint. The clocks do not depend on the ash and neutron rates. -/
theorem all (i : 0 < m) (a : 0 < η) (a' : η < 1) :
    ∃ R > (0:ℝ), ∃ A ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), ∀ r : Measurement dc,
    let k := 1+α 0+α 2
    let B := affine d (α 0) (α 2)
    let C := Price b w Λ L m η
    (m*k^2 ≤ coefficient d (α 0) (α 2) →
      Band (electricJoules dc) (coefficient d (α 0) (α 2)) η k (early R α) A C) ∧
    ∀ D : Set Space, MeasurableSet D → D ⊆ expand Λ v.W →
      ∀ e : Space, ‖e‖ = 1 → m*k^2 ≤ Sensor.price D e B →
        Band (measuredJoules dc D e r) (Sensor.price D e B) η k (early R α) A C := by
  obtain ⟨R,q,A,u,l⟩ := Exposure.joint d i a a'
  refine ⟨R,q,A,u,?_⟩
  intro α p dc r k B C
  obtain ⟨g,h⟩ := l α p dc r
  have j : 0 < 1+α 0+α 2 := by linarith only [p 0,p 2]
  constructor
  · intro z
    exact build d i a a' j z (fun _ ht => electric_linear r ht)
      (total_readout d r p) (affine_quartic d r p) (g z)
  intro D m j e n z
  exact observed d r i a a' p m j n z (h D m j e n z)

/-- An initially reaction-free rim has no fast-helium penalty in the
lower estimate. The polarized window need not contain a prescribed band. -/
theorem cold (h : Off d δ) (i : 0 < m) (a : 0 < η) (a' : η < 1) :
    ∃ R > (0:ℝ), ∃ A ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), ∀ r : Measurement dc,
    let k := 1+α 0+α 2
    let B := affine d (α 0) (α 2)
    ∀ D : Set Space, MeasurableSet D → D ⊆ rim v w Λ δ →
      ∀ e : Space, ‖e‖ = 1 → m*k^2 ≤ Sensor.price D e B →
        Band (measuredJoules dc D e r) (Sensor.price D e B) η k (coldEarly R α)
          A (Price b w Λ L m η) := by
  obtain ⟨R,q,A,u,l⟩ := h.joint d i a a'
  refine ⟨R,q,A,u,?_⟩
  intro α p dc r k B D m j e n z
  exact observed d r i a a' p m (j.trans (rim_inside d _)) n z (l α p dc r D m j e n z)

end Refit
end Relaxation
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
