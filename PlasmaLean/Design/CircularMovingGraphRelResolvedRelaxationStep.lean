/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationBlock

/-! # Every sensor detects a strictly positive drop on fixed exposure steps -/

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

variable (d : BalancedPulse b W S w Λ L F hi rate)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H}
variable {x₁ x₂ : ℝ}
variable {η z : ℝ}
variable {m : ℝ → ℝ} {C j k U : ℝ}
open Sensor

theorem step_lower (h : Polarized d m C) (o : 0 < δ) (g : 0 < k) {R : ℝ} (a : 0 ≤ R) :
    ∃ j > (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc k (R+k),
    ∀ D : Set Space, rim v w Λ δ ⊆ D → ∀ e : Space, ‖e‖ = 1 →
      j ≤ ‖Sensor.probe D e (step d.profile.data k x s)‖ := by
  obtain ⟨⟨⟨x,s⟩,e⟩,⟨⟨p,q⟩,u⟩,w⟩ :=
    (compact_block R k).exists_isMinOn (block_ne a k)
      (step_cont d.profile.data g R (rim v w Λ δ))
  have n := mem_sphere_zero_iff_norm.mp u
  have y := secant_gap d (all_visible h o Subset.rfl n) p.1 (sub_nonneg.mpr p.2)
    (by linarith : 0 < x+(1-x)) (g.trans_le q.1) (lt_add_of_pos_right s g)
  refine ⟨_,norm_pos_iff.mpr y.nonzero,?_⟩
  intro x p s q D z e n
  exact (@w ((x,s),e) ⟨⟨p,q⟩,mem_sphere_zero_iff_norm.mpr n⟩).trans
    (probe_mono z _ _)

theorem step_energy (h : Visible (current₀ d) P) (g : 0 < k) (i : 0 < j)
    (p : 0 ≤ x₁) (q : 0 ≤ x₂) (r : x₁+x₂ = 1) (u : 0 < s)
    (m : j ≤ ‖P (step d.profile.data k x₁ s)‖) :
    curve d.profile.data P x₁ x₂ (s+k) + energyRate j ≤ curve d.profile.data P x₁ x₂ s := by
  let A := secant d.profile.data x₁ x₂ (s+k)
  let B := secant d.profile.data x₁ x₂ s
  have z := secant_gap d h p q (by rw [r];exact zero_lt_one) u (lt_add_of_pos_right s g)
  have n := h.pair (secant_along d p q (add_pos u g).le) z.1
  have l := norm_add_sq_real (P A) (P (B-A))
  rw [← map_add,add_sub_cancel] at l
  rw [step,show 1-x₁ = x₂ by linarith] at m
  rw [curve,curve,energyRate,energyRate,energyRate,← mul_add]
  apply mul_le_mul_of_nonneg_left _ unit_pos.le
  change ‖P A‖^2 + j^2 ≤ ‖P B‖^2
  linarith only [l,n,pow_le_pow_left₀ i.le m 2]

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
