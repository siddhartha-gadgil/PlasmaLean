/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationConvexCurve

/-! # Linear separation on both sides of the threshold -/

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

variable {f : ℝ → ℝ} {U k B z : ℝ}

theorem left_chord (h : ConvexOn ℝ (Ioi 0) f) (m : StrictAntiOn f (Ioi 0))
    (j : 0 < U) (o : 0 < k) (p : 0 < z) (q : z < B)
    (w : f B + U ≤ f z) (a : 0 < s) (b : s ≤ z-k) :
    f z + k*U/B ≤ f s := by
  have l : s < z := by linarith
  have r := h.secant_mono_aux1 a (p.trans q) l q
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (p.trans q)]
  have e : k*U ≤ (z-s)*(f z - f B) :=
    mul_le_mul (by linarith) (by linarith) j.le (sub_pos.mpr l).le
  linarith only [r,e,mul_pos p (sub_pos.mpr (m a p l))]

theorem right_chord (h : ConvexOn ℝ (Ioi 0) f) (m : StrictAntiOn f (Ioi 0))
    (j : 0 < U) (o : 0 < k) (i : k ≤ B) (p : 0 < z) (q : z < B)
    (w : f B + U ≤ f z) (b : z+k < s) :
    f s + k*U/B ≤ f z := by
  have l : z < s := by linarith
  have u := p.trans l
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (p.trans q)]
  rcases lt_or_ge s B with e|e
  · have r := h.secant_mono_aux1 p (p.trans q) l e
    have y : k*U ≤ (s-z)*(f z - f B) :=
      mul_le_mul (by linarith) (by linarith) j.le (sub_pos.mpr l).le
    linarith only [r,y,mul_pos p (sub_pos.mpr (m p u l))]
  have r := m.antitoneOn (p.trans q) u e
  exact (mul_le_mul i (show U ≤ f z-f s by linarith) j.le (p.trans q).le).trans_eq (mul_comm ..)

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
