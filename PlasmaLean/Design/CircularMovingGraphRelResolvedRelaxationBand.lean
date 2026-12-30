/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationRelative

/-! # Two-sided energy bounds throughout the electric transition -/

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

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H}

theorem velocity_band (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (h : Visible (current₀ d₀) P) (u : ‖P‖ ≤ 1) {m : ℝ} (a : 0 < m) (g : Sees d₀ P m)
    (p : ∀ i, 0 ≤ α i) (y : 0 < t)
    (j : ‖velocity dc t - profile d₀.profile.data (α 0*t) (α 2*t)‖ ≤
        m/4 * min 1 ((α 0+α 2)*t)) :
    let L := min 1 ((α 0+α 2)*t)
    ‖P (velocity dc t)‖ ∈ Icc (m/4*L) ((ceiling d₀ + m/4)*L) := by
  intro L
  have low := profile_lower d₀ h a g (mul_nonneg (p 0) y.le) (mul_nonneg (p 2) y.le)
  have high := profile_upper d₀ h u (mul_nonneg (p 0) y.le) (mul_nonneg (p 2) y.le)
  have z := (contraction u _).trans j
  rw [map_sub] at z
  obtain ⟨i,k⟩ := abs_le.mp ((abs_norm_sub_norm_le _ _).trans z)
  rw [← add_mul] at low high
  dsimp only [L]
  constructor <;> linarith only [low,high,i,k]

def energyRate (m : ℝ) := pressureUnit * SI.light^3 / 2 * m^2

theorem energyRate_pos {a : ℝ} (p : 0 < a) : 0 < energyRate a :=
  mul_pos unit_pos (pow_pos p _)

/-- The time factor for the order of the energy through the crossover.
The launch, pulse tolerance and observation band are fixed. -/
def scale (α : Fin 6 → ℝ) (t : ℝ) :=
  t^2 * (min 1 ((α 0+α 2)*t))^2

theorem band_energy (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (h : Visible (current₀ d₀) P) (u : ‖P‖ ≤ 1) {m : ℝ} (a : 0 < m) (g : Sees d₀ P m)
    (p : ∀ i, 0 ≤ α i) (y : 0 < t)
    (j : ‖velocity dc t - profile d₀.profile.data (α 0*t) (α 2*t)‖ ≤
        m/4 * min 1 ((α 0+α 2)*t))
    {E : ℝ} (b : E/t^2 = energyRate ‖P (velocity dc t)‖) :
    E ∈ Icc (energyRate (m/4) * scale α t) (energyRate (ceiling d₀+m/4) * scale α t) := by
  let L := min 1 ((α 0+α 2)*t)
  have l : 0 ≤ L := le_min zero_le_one (mul_nonneg (add_nonneg (p 0) (p 2)) y.le)
  obtain ⟨i,k⟩ := velocity_band d₀ h u a g p y j
  have e (f : ℝ) : energyRate f * scale α t = energyRate (f*L) * t^2 := by
    unfold energyRate scale L
    ring
  rw [e,e]
  constructor
  · rw [← le_div_iff₀ (pow_pos y 2),b]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) i 2) unit_pos.le
  rw [← div_le_iff₀ (pow_pos y 2),b]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) k 2) unit_pos.le

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
