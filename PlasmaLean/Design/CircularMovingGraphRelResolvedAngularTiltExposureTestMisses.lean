/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTestRobust
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumJoint

/-! # Exclude every quartic fit, including a re-estimated coefficient -/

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


namespace Exposure

variable {F Y : ℝ → ℝ} {y η : ℝ}

def Misses (Y : ℝ → ℝ) (t y η : ℝ) :=
  ∀ H : ℝ, ∃ s, Five t s ∧ η*(H*(s/y)^4) < |Y (s/y) - H*(s/y)^4|

theorem Varies.misses (h : Varies F t η) (u : 1 ≤ t) (p : 0 < y)
    (w : ∀ s, Five t s → Y (s/y) / (s/y)^4 = pressureUnit * SI.light^3 / 8 * F s) :
    Misses Y t y η := by
  intro H
  let B := pressureUnit * SI.light^3 / 8
  have a : 0 < B := by
    have l := light_pos
    have q : 0 < pressureUnit := by norm_num [pressureUnit,Fusion.keV]
    unfold B
    positivity
  obtain ⟨s,k,g⟩ := h (H/B)
  refine ⟨s,k,?_⟩
  have v := (zero_lt_one.trans_le u).trans_le (k.mem u).1
  have q : 0 < (s/y)^4 := by positivity
  have m := mul_lt_mul_of_pos_left g (mul_pos a q)
  have j : Y (s/y) = B*F s*(s/y)^4 := (div_eq_iff q.ne').mp (w s k)
  rw [← abs_of_pos (mul_pos a q),← abs_mul,abs_of_pos (mul_pos a q)] at m
  rw [j,show B*F s*(s/y)^4-H*(s/y)^4 = B*(s/y)^4*(F s-H/B) by field_simp,
    show η*(H*(s/y)^4) = B*(s/y)^4*(η*(H/B)) by field_simp]
  exact m

theorem Misses.duration (h : Misses Y t y η) (u : 1 ≤ t) (p : 0 < y)
    {H : ℝ} (j : Tritium.Fits Y H η T) : T < 5*t/y := by
  by_contra! k
  obtain ⟨s,q,z⟩ := h H
  obtain ⟨l,r⟩ := q.mem u
  exact z.not_ge (j _ ⟨div_pos ((zero_lt_one.trans_le u).trans_le l) p,
    (div_le_div_of_nonneg_right r p.le).trans k⟩)

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
