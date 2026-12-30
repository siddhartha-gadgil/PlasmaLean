/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGrossInverse

/-! # Small cells defeat any uniform fractional transport cap -/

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

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

theorem eventually_inverse {a : ℝ} (p : 0 < a) (m : ℝ) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, m < a/(2*ρ) := by
  have h : Continuous (fun u : ℝ => m*(2*u)) := by fun_prop
  have q : m*(2*(0:ℝ)) < a := by simpa
  filter_upwards [self_mem_nhdsWithin,(h.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually
    (gt_mem_nhds q)] with ρ j k
  exact (lt_div_iff₀ (mul_pos two_pos (show 0 < ρ from j))).mpr k

namespace Measurement
variable (r : Measurement d)
variable (h : d.Preserved y r.cells)
include h

/-- At every fixed machine size and on this fixed trajectory, ratios
in each individual direction diverge as the cut shrinks. -/
theorem tiny_crossings (k : v.Fits U δ) (m j : ℝ) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0,
    let o := (SI.light*Λ) • U
    let N := Gross.population r.input.state.signals (ball o ρ)
    let X := Gross.sphereChart o ρ
    0 < ρ ∧ Gross.Flat r.system X (Gross.phase x) ∧ (∀ i, 0 < N i) ∧
    ∀ σ : ℝ, |σ| = 1 →
      (∀ i, m * N i < r.count X i σ I) ∧ j * N .electron < r.joulesAt X σ I := by
  obtain ⟨n,e⟩ := unit_coefficients x
  have c (i) := eventually_inverse (n i) m
  filter_upwards [Ioc_mem_nhdsGT (mul_pos (mul_pos light_pos d.length) k.radius),
    c .deuterium,c .tritium,c .electron,eventually_inverse e j] with ρ p a b z t
  have s (i) : 0 < Gross.population r.input.state.signals (ball ((SI.light*Λ) • U) ρ) i := by
    rw [r.ball_population h k p]
    exact mul_pos (pow_pos p.1 3) (Gross.initial_pos (Gross.ball_volume_pos _ one_pos) i)
  refine ⟨p.1,r.phase_flat h (r.physical_sphere h k p),s,fun σ w => ?_⟩
  obtain ⟨f,g⟩ := r.sphere_ratios h k p w
  refine ⟨fun i => (lt_div_iff₀ (s i)).mp ?_,(lt_div_iff₀ (s .electron)).mp ?_⟩
  · rw [f]
    cases i <;> assumption
  rw [g]
  exact t

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
