/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinSimilarity

/-! # The exact normalized spectral response of the two calibrated populations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open GraphMetric GraphMetric.Cuts Mild.Pulse.Spatial

namespace Einstein

open Gyro Filter Topology

open Kernel

namespace Similarity

/-- Integrability assumptions on a normalized template. The stock
must also be positive. This does not assert that a given P is a
physically admissible emitted spectrum. -/
structure Template (p : Calibrated) (P : ℝ → Measure ℝ) (θ : ℝ → ℝ) : Prop where
  positive : 0 < stock θ
  low : Integrable (fun v => p.low.density v * heating mass P θ (shellK mass v))
  high : Integrable (fun v => p.high.density v * heating mass P θ (shellK mass v))

/-- This efficiency is fully specified by two real integrals and
the shape of the radiation spectrum. Its sign need not be positive. -/
def efficiency (c : Control) (P : ℝ → Measure ℝ) (θ : ℝ → ℝ) (t : ℝ) :=
  mix (c.u t) (c.p.low.mean (heating mass P θ)) (c.p.high.mean (heating mass P θ)) / stock θ

theorem efficiency_cont (c : Control) (P : ℝ → Measure ℝ) (θ : ℝ → ℝ) :
    ContinuousOn (efficiency c P θ) (Icc 0 10) := by
  have y : ContinuousOn c.u (Icc 0 10) :=
    fun _ h => (c.du h).continuousAt.continuousWithinAt
  unfold efficiency mix
  fun_prop

variable {P : ℝ → Measure ℝ} {θ : ℝ → ℝ} {c : Control}
    {t : ℝ} {a : Preparation} {u : ℝ} (x : Zone a u 1)

theorem Template.mix (w : Template c.p P θ) (h : t ∈ Icc 0 10) :
    (c.profile h).mean (heating mass P θ) =
      Rel.mix (c.u t) (c.p.low.mean (heating mass P θ)) (c.p.high.mean (heating mass P θ)) := by
  unfold Profile.mean
  simp only [Control.profile,Calibrated.blend,Rel.mix,add_mul,mul_assoc]
  rw [integral_add (w.low.const_mul _) (w.high.const_mul _),integral_const_mul,integral_const_mul]

theorem Template.response (w : Template x.control.p P θ) (h : t ∈ Icc 0 10) :
    returnPower P θ (Gross.phase x 2 t) / stock θ = efficiency x.control P θ t := by
  rw [returnPower,Gross.phase_eq x 2 h,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity)]
  change (10^20*(1:ℝ)) * (∫ v, heating mass P θ (shellK mass v)
    ∂(x.control.profile h).law) / 10^20 / stock θ = _
  rw [← (x.control.profile h).mean_eq,w.mix h,efficiency]
  ring

theorem Template.read (w : Template x.control.p P θ) (h : t ∈ Icc 0 10)
    {b : ℝ} (p : 0 < b) (A : ℝ) :
    returnPower (radiation b P) (light b A θ) (Gross.phase x 2 t) =
      efficiency x.control P θ t / b * stock (light b A θ) := by
  rw [coefficient p P θ A _ w.positive,w.response x h]

end Similarity

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
