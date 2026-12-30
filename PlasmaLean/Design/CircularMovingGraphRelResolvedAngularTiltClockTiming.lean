/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltClockMaxwell
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerTiming

/-! # The same electric estimate on all compact cones and at high active rates -/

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


theorem electric_clock (d₀ : BalancedPulse b W S w Λ L F hi rate) (p : 0 < δ) :
    ∃ R > (0:ℝ), ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), Measurement d →
    ∀ U ≥ (1:ℝ), (R ≤ 1+α 0+α 2 ∨ ‖α‖ ≤ U*(1+α 0+α 2)) →
    ∀ t > (0:ℝ), (1+α 0+α 2)*t ≤ c/U →
      ‖normalizedElectric d t - affine d₀ (α 0) (α 2)‖ ≤ δ * (1+α 0+α 2) := by
  obtain ⟨R,k,c,q,j⟩ := electric_uniform d₀ p
  obtain ⟨a,u,w⟩ := electric_six d₀ p
  refine ⟨R,k,min c a,⟨lt_min q.1 u.1,(min_le_left ..).trans q.2⟩,?_⟩
  intro α hp d r U m y t pt ht
  rcases y with v|v
  · exact j α hp d r v t pt (ht.trans ((div_le_self (le_min q.1.le u.1.le) m).trans
      (min_le_left ..)))
  have b : 1 ≤ 1+α 0+α 2 := (le_add_of_nonneg_right (hp 0)).trans
    (le_add_of_nonneg_right (hp 2))
  have x := max_le (le_mul_of_one_le_left (zero_le_one.trans b) m) v
  refine w α hp d r t pt ((mul_le_mul_of_nonneg_right x pt.le).trans ?_)
  rw [mul_assoc,mul_comm U]
  exact ((le_div_iff₀ (zero_lt_one.trans_le m)).mp ht).trans (min_le_right ..)

theorem joint_clock (d₀ : BalancedPulse b W S w Λ L F hi rate)
    {m η : ℝ} (i : 0 < m) (p : 0 < η) (q : η < 1) :
    ∃ R > (0:ℝ), ∃ a ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), ∀ r : Measurement d,
    ∀ U ≥ (1:ℝ), (R ≤ 1+α 0+α 2 ∨ ‖α‖ ≤ U*(1+α 0+α 2)) →
    let k := 1+α 0+α 2
    let B := affine d₀ (α 0) (α 2)
    let C := lateBound (linearPrice b w Λ L) m η
    (m*k^2 ≤ coefficient d₀ (α 0) (α 2) →
      TimeBand (electricJoules d) (coefficient d₀ (α 0) (α 2)) η k (a/U) C) ∧
    ∀ D : Set Space, MeasurableSet D → D ⊆ expand Λ v.W →
      ∀ e : Space, ‖e‖ = 1 → m*k^2 ≤ Sensor.price D e B →
        TimeBand (Sensor.measuredJoules d D e r) (Sensor.price D e B) η k (a/U) C := by
  obtain ⟨δ,h,j⟩ := relative_transfer i p q
  obtain ⟨R,o,a,g,z⟩ := electric_clock d₀ h
  refine ⟨R,o,a,g,?_⟩
  intro α hp d r U m f k B C
  have b₀ : 1 ≤ k := (le_add_of_nonneg_right (hp 0)).trans (le_add_of_nonneg_right (hp 2))
  have u : 0 < k := zero_lt_one.trans_le b₀
  have w := z α hp d r U m f
  have v : a/U ∈ Ioc (0:ℝ) 1 := ⟨div_pos g.1 (zero_lt_one.trans_le m),
    (div_le_one (zero_lt_one.trans_le m)).mpr (g.2.trans m)⟩
  have y : project B = B := slope_electric d ((slope_iff d₀ r hp).mpr rfl)
  constructor
  · intro c
    refine total_of_band hp r q i v c ?_
    intro t ht x H
    exact j k u ‖normalizedElectric d t‖ ‖B‖ _ H t (norm_nonneg _) (norm_nonneg _)
      ht.1 (electric_exact d t) rfl c ((abs_norm_sub_norm_le ..).trans (w _ ht.1 x))
  intro D h₁ h₂ e n c
  refine timeBand_of_bounds q i b₀ v c ?_ ?_
  · intro t ht
    rw [Sensor.measured_eq d D e r h₁ h₂ ht]
    exact (joules_le d D e n t).trans (electric_linear r ht)
  intro t ht x
  have l : t ∈ Icc (0:ℝ) 10 := ⟨ht.1.le,ht.2.trans (by norm_num)⟩
  rw [Sensor.measured_eq d D e r h₁ h₂ l]
  exact j k u _ ‖Sensor.probe D e B‖ _ _ t (norm_nonneg _) (norm_nonneg _) ht.1
    (directional_exact d D e t) rfl c ((probe_gap D e n (project_idempotent _) y).trans (w _ ht.1 x))


end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
