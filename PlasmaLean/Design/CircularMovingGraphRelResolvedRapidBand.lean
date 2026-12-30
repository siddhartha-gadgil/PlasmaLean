/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidBound

/-! # Reference constants for a rapidly scattering particle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain

open Gross Gross.Tree Transition
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
namespace Magnetic.Rapid

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ r P V t L : ℝ} {s : Phase}

def displacement (C P : ℝ) := SI.light * P^3 * C

def streaming (C P : ℝ) (i : Fin 4) :=
  SI.light / SI.rest i * C +
    SI.light * P^2 * (|Collar.coupling i| * (SI.light*C) * C + P * (C*SI.light))

def noise (C P : ℝ) := SI.light^2 * P^3 * C^2

def threshold (C P : ℝ) (i : Fin 4) :=
  1 + displacement C P + 10 * streaming C P i + 32 * noise C P

variable {C : ℝ}

theorem constants (d : 0 < C) (p : 0 ≤ P) (i : Fin 4) :
    1 ≤ threshold C P i ∧ displacement C P ≤ threshold C P i ∧
      10*streaming C P i ≤ threshold C P i ∧ 32*noise C P ≤ threshold C P i := by
  have := light_pos
  have := SI.rest_pos i
  have e : 0 ≤ displacement C P := by unfold displacement; positivity
  have f : 0 ≤ streaming C P i := by unfold streaming; positivity
  have g : 0 ≤ noise C P := by unfold noise; positivity
  unfold threshold
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-- At this width both the transport term and the quadratic variation have
the size required by the fixed detector. -/
structure Band (k : Collar B) (i : Fin 4) (C P ℓ t r : ℝ) : Prop where
  length : 1 ≤ ℓ
  rate : 1 ≤ t
  positive : 0 < r
  small : 10*r < k.δ
  gap : displacement C P / (t * ℓ) ≤ r
  slope : streaming C P i / (t * ℓ) ≤ r / 10
  jitter : noise C P / (t * ℓ^2) ≤ r^2 / 32

theorem band (k : Collar B) (d : 0 < C) (p : 0 ≤ P)
    (l : 1 ≤ ℓ) (a : 1 ≤ t) (q : 0 < r)
    (h : threshold C P i ≤ Real.sqrt t * (ℓ*r)) (s : 10*r < k.δ) :
    Band k i C P ℓ t r := by
  have v : 0 < t := one_pos.trans_le a
  have u : 0 < ℓ := one_pos.trans_le l
  obtain ⟨e,g,o,z⟩ := constants d p i
  have t₁ : Real.sqrt t ≤ t := Real.sqrt_le_iff.mpr ⟨v.le,by nlinarith⟩
  have t₂ := h.trans (mul_le_mul_of_nonneg_right t₁ (by positivity : 0 ≤ ℓ*r))
  have t₃ : threshold C P i ≤ t * (ℓ*r)^2 := by
    have f := e.trans h
    have j : Real.sqrt t * (ℓ*r) ≤ (Real.sqrt t * (ℓ*r))^2 := by nlinarith
    rw [mul_pow,Real.sq_sqrt v.le] at j
    exact h.trans j
  refine ⟨l,a,q,s,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    exact (g.trans t₂).trans_eq (by ring)
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [o.trans t₂]
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [z.trans t₃]

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
