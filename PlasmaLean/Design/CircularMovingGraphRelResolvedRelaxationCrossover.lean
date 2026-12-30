/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationBand

/-! # A simultaneous quartic-to-quadratic crossover for total and directional electric energy -/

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

open Sensor

/-- A single pair of positive constants works at every time up to a fixed
cutoff, even when the transition occurs much earlier than this cutoff. -/
def Crossover (_d₀ : BalancedPulse b W S w Λ L F hi rate) (δ : ℝ) : Prop :=
  ∃ N > (0:ℝ), ∃ σ ∈ Ioc (0:ℝ) 1, ∃ a > (0:ℝ), ∃ b₁ > (0:ℝ),
  ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → N ≤ α 0+α 2 →
  ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), ∀ r : Measurement d,
  ∀ t ∈ Ioc (0:ℝ) σ,
    electricJoules d t ∈ Icc (a * scale α t) (b₁ * scale α t) ∧
    ∀ D : Set Space, MeasurableSet D → rim v w Λ δ ⊆ D → D ⊆ expand Λ v.W →
      ∀ e : Space, ‖e‖ = 1 →
      measuredJoules d D e r t ∈ Icc (a * scale α t) (b₁ * scale α t)

theorem early_scale (h : (α 0+α 2)*t ≤ 1) :
    scale α t = (α 0+α 2)^2 * t^4 := by
  rw [scale,min_eq_right h]
  ring

theorem late_scale (h : 1 ≤ (α 0+α 2)*t) : scale α t = t^2 := by
  rw [scale,min_eq_left h,one_pow,mul_one]

theorem crossover {m : ℝ → ℝ} {C : ℝ}
    (h : Polarized d m C) (o : 0 < δ) : Crossover d δ := by
  obtain ⟨j,k,l,g⟩ := common_floor h o
  have a : 0 < j/4 := by positivity
  obtain ⟨N,i,σ,p,u⟩ := relative_profile d a
  refine ⟨N,i,σ,p,_,energyRate_pos a,_,energyRate_pos (add_pos (ceiling_pos d) a),?_⟩
  intro ξ r v₀ y m t ht
  have b := u ξ r v₀ y m t ht
  refine ⟨band_energy d (launch_visible d) electric_projection k l r ht.1 b (energy_identity y t),?_⟩
  intro D h₁ sub h₂ e n
  have w : t ∈ Icc (0:ℝ) 10 := ⟨ht.1.le,ht.2.trans (p.2.trans (by norm_num))⟩
  rw [measured_eq y D e m h₁ h₂ w]
  exact band_energy d (all_visible h o sub n) (probe_cap D n) k (g D sub e n)
    r ht.1 b (meter_identity y D e t)

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
