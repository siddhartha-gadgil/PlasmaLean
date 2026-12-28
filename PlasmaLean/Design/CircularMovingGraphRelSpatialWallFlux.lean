/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialWallActive

/-! # Causal absorption from the measured free-free radiation field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


variable {Λ : ℝ} {s : Sensors}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

open Pulse PhaseData Spatial Cuts

variable {ε C : ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {ι : Type}

/-- No pre-pulse irradiation and no additional heat source. Every nonzero
incident flux on any patch requires an arrival from the modeled pulse.
This also covers channels with singular arrival kernels. -/
def MeteredRun.CausalLoad (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    (q : ι → ℝ → ℝ) : Prop :=
  ∀ i t, t ∈ Icc (0:ℝ) 10 → q i t ≠ 0 → r.arrival t

/-- Geometry forces every causal wall flux to vanish throughout the test. -/
theorem MeteredRun.CausalLoad.zero {q : ι → ℝ → ℝ} (h : r.CausalLoad q)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pl : 0 < Λ) (sep : WallSeparated v W Λ) (j : ι) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) :
    q j t = 0 := by
  by_contra a
  exact r.no_arrival wall pl sep ht (h j t ht a)

/-- A distributed response in W/m² to a volumetric power in W/m³. The
kernel has units 1/(m² s). Only the causally accessible volume contributes. -/
def retardedFlux (w : ι → Space) (K : ι → ℝ → ℝ → Space → ℝ)
    (f : ℝ → Space → ℝ) (i : ι) (t : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..t, ∫ z in closedBall (w i) (SI.light*(t-u)), K i t u z * f u z

/-- No bound on absorptivity is used for this implication. The deposit
of every pulse source of the displayed form requires a causal arrival. -/
theorem MeteredRun.retarded {w : ι → Space}
    (hw : ∀ i, w i ∈ frontier (Dilation.back (SI.light*Λ) ⁻¹' W))
    (K : ι → ℝ → ℝ → Space → ℝ) {f : ℝ → Space → ℝ}
    (e : ∀ u ∈ Icc (0:ℝ) 10, ∀ᵐ z ∂volume, f u z ≠ 0 → z ∈ r.origins u) :
    r.CausalLoad (retardedFlux w K f) := by
  intro i t ht a
  by_contra b
  apply a
  rw [retardedFlux,intervalIntegral.integral_of_le ht.1]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have q := Ioc_subset_Icc_self hu
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_closedBall,
    ae_restrict_of_ae (e u (Icc_subset_Icc_right ht.2 q))] with z hz p
  have g : f u z = 0 := by
    by_contra h
    exact b ⟨u,q,z,p h,w i,hw i,mem_closedBall.mp hz⟩
  exact mul_eq_zero_of_right _ g

/-- The actual free-free power of this solution supplies a causal flux
for any delay kernel restricted to light cones. -/
theorem MeteredRun.radiation_flux (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    {w : ι → Space} (hw : ∀ i, w i ∈ frontier (Dilation.back (SI.light*Λ) ⁻¹' W))
    (K : ι → ℝ → ℝ → Space → ℝ) :
    r.CausalLoad (retardedFlux w K r.input.powers.rad) :=
  MeteredRun.retarded hw K fun _ _ => origin_of_activity fun _ e =>
    Or.inr (Or.inr (Or.inr (Or.inl e)))

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
