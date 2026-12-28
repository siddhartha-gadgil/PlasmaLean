/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGyroCooling

/-! # Early excess and a full-pulse margin for a prescribed escaping fraction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open GraphMetric GraphMetric.Cuts Mild.Pulse.Spatial

namespace Gyro


open Filter Topology

variable (c : Control) {t B : ℝ}

/-- Gross isotropic power divided by field squared, extended by the
same interpolation outside the interval of the pulse. -/
def gross (t : ℝ) :=
  let f := properSq (restEnergy Bosch.electron)
  coefficient epsVac * mix (c.u t) (c.p.low.mean f) (c.p.high.mean f)

theorem gross_eq (h : t ∈ Icc 0 10) : gross c t = emission (c.profile h) := by
  unfold emission Control.profile
  rw [Calibrated.blend_mean]
  · rfl
  intro _ _
  unfold properSq
  fun_prop

theorem continuous_gross : ContinuousOn (gross c) (Icc 0 10) := by
  have cu : ContinuousOn c.u (Icc 0 10) :=
    fun _ h => (c.du h).continuousAt.continuousWithinAt
  unfold gross mix
  fun_prop

theorem gross_bounds (h : t ∈ Icc 0 10) : gross c t ∈ Icc (4.45:ℝ) 8.65 := by
  rw [gross_eq c h]
  exact rate c h

/-- Instantaneous loss per initial electron for an effective escaping
fraction f at a prescribed field B, in keV per second. -/
def loss (B : ℝ) (f : ℝ → ℝ) (t : ℝ) := gross c t * (f t*B^2)

theorem margin {f : ℝ → ℝ} (h : t ∈ Icc 0 10) (p : 0 ≤ f t) (s : f t*B^2 ≤ 1) :
    0 ≤ loss c B f t ∧ 0.16 < c.C t - loss c B f t := by
  have g := gross_bounds c h
  have a : 0 ≤ gross c t := by linarith only [g.1]
  unfold loss
  exact ⟨mul_nonneg a (by positivity),by
    linarith only [cooling_floor c h,g.2,mul_le_mul_of_nonneg_left s a]⟩

/-- A uniform window for all field strengths and escape laws satisfying
the threshold in that window. The initial margin is strictly positive. -/
theorem window :
    ∃ d : ℝ, d ∈ Ioc (0:ℝ) 10 ∧ ∀ t ∈ Ioo 0 d, c.C t + 0.01 < gross c t * 3.7 := by
  have h : (0:ℝ) ∈ Icc 0 10 := by norm_num
  have g : 6.9 ≤ gross c 0 := (gross_eq c h).symm ▸ launch c
  have f : ContinuousOn (fun t => gross c t * 3.7 - c.C t) (Icc 0 10) :=
    ((continuous_gross c).mul continuousOn_const).sub c.continuous_C
  have b : ∀ᶠ t in 𝓝[Icc 0 10] (0:ℝ), 0.01 < gross c t * 3.7 - c.C t :=
    (f _ h).eventually (lt_mem_nhds (by
      dsimp
      linarith only [g,cooling_launch c]))
  obtain ⟨d,p,q⟩ := Metric.mem_nhdsWithin_iff.mp b
  refine ⟨min d 10,⟨lt_min p (by norm_num),min_le_right _ _⟩,?_⟩
  intro t ht
  obtain ⟨l,r⟩ := lt_min_iff.mp ht.2
  have a : t ∈ Metric.ball (0:ℝ) d := by
    simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ht.1] using l
  have z : 0.01 < gross c t * 3.7 - c.C t := q ⟨a,ht.1.le,r.le⟩
  linarith only [z]

theorem excess {f : ℝ → ℝ} (h : t ∈ Icc 0 10)
    (w : c.C t + 0.01 < gross c t * 3.7) (s : 3.7 ≤ f t*B^2) :
    c.C t + 0.01 < loss c B f t := by
  have a := (gross_bounds c h).1
  exact w.trans_le (mul_le_mul_of_nonneg_left s (by linarith only [a]))

end Gyro
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
