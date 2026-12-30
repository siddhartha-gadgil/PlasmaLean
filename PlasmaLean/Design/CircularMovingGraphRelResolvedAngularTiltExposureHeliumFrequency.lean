/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumScore
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumZero

/-! # A bounded angular relaxation rate agreeing on the helium birth shell -/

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

namespace Helium

open Rel.Transfer Rel.Kernel.Local.Reaction

/-- Clamp only outside the particle energies used by the model. -/
def radius (e : ℝ) :=
  let a := max 1 (min e 7000)
  Real.sqrt (a * (2*Collision.A+a))

def freq (e : ℝ) := 2 / radius e ^ 3

theorem radius_pos (e : ℝ) : 0 < radius e := by
  unfold radius
  have m := Collision.positive.2.2.1
  dsimp
  positivity

theorem freq_pos (e : ℝ) : 0 < freq e := by
  have := radius_pos e
  unfold freq
  positivity

theorem freq_cont : Continuous freq := by
  apply continuous_const.div
  · unfold radius
    fun_prop
  exact fun e => (pow_pos (radius_pos e) 3).ne'

theorem radius_strict : StrictMonoOn radius (Icc (1:ℝ) 7000) := by
  intro e i f j p
  unfold radius
  simp only [min_eq_left i.2,min_eq_left j.2,max_eq_right i.1,max_eq_right j.1]
  have m := Collision.positive.2.2.1
  have k := zero_lt_one.trans_le i.1
  apply Real.sqrt_lt_sqrt (by positivity)
  exact mul_lt_mul p (add_le_add le_rfl p.le) (by positivity) (k.trans p).le

theorem freq_strict : StrictAntiOn freq (Icc (1:ℝ) 7000) := by
  intro e i f j p
  exact div_lt_div_of_pos_left (by norm_num) (pow_pos (radius_pos e) _)
    (pow_lt_pow_left₀ (radius_strict i j p) (radius_pos _).le (by decide))

theorem freq_anti : Antitone freq := by
  intro e f h
  have k := freq_strict.antitoneOn (show max 1 (min e 7000) ∈ Icc (1:ℝ) 7000 from
    ⟨le_max_left ..,max_le (by norm_num) (min_le_right ..)⟩)
    (show max 1 (min f 7000) ∈ Icc (1:ℝ) 7000 from
      ⟨le_max_left ..,max_le (by norm_num) (min_le_right ..)⟩)
    (max_le_max le_rfl (min_le_min h le_rfl))
  simpa [freq,radius,min_eq_left (show max 1 (min e 7000) ≤ (7000:ℝ) by exact max_le (by norm_num) (min_le_right ..)),
    min_eq_left (show max 1 (min f 7000) ≤ (7000:ℝ) by exact max_le (by norm_num) (min_le_right ..)),max_assoc] using k

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
