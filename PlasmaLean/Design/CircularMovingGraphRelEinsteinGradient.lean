/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAngular

/-! # A gradient bound fixed before the pulse settings and field strength -/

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

namespace Radial

open Kernel

/-- Only the two fixed reference profiles enter this bound. -/
structure Gradient (p : Calibrated) (L : ℝ) : Prop where
  positive : 0 < L
  low : Bounded p.low L
  high : Bounded p.high L

theorem gradient (p : Calibrated) : ∃ L, Gradient p L := by
  obtain ⟨l,m,v⟩ := bounded p.low
  obtain ⟨h,_,w⟩ := bounded p.high
  exact ⟨max l h,m.trans_le (le_max_left _ _),
    fun r hr => (v r hr).trans (le_max_left _ _),fun r hr => (w r hr).trans (le_max_right _ _)⟩

variable {L : ℝ}

theorem Gradient.mixture {p : Calibrated} (g : Gradient p L)
    {u : ℝ} (h : u ∈ Icc 13 31) : Bounded (p.blend h) L := by
  intro r hr
  have l := (line_smooth p.low).differentiable (by decide) r
  have m := (line_smooth p.high).differentiable (by decide) r
  have eq : line (p.blend h) =
      (fun r => (1-(u-13)/18) * line p.low r) + (fun r => (u-13)/18*line p.high r) := rfl
  rw [eq,((l.hasDerivAt.const_mul _).add (m.hasDerivAt.const_mul _)).deriv]
  have a : 0 ≤ 1-(u-13)/18 := by linarith only [h.2]
  have b : 0 ≤ (u-13)/18 := by linarith only [h.1]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg a,abs_of_nonneg b]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (g.low r hr) a)
    (mul_le_mul_of_nonneg_left (g.high r hr) b))
  exact le_of_eq (by ring)

theorem Gradient.law {a : Preparation} {u : ℝ} (x : Zone a u 1)
    (g : Gradient a.p L) {t : ℝ} (h : t ∈ Icc 0 10) :
    Bounded (x.control.profile h) L :=
  g.mixture (x.control.inside h)

end Radial

namespace Doppler
open Kernel Similarity Radial
variable {P : ℝ → Measure ℝ} {σ : Measure Shift} {θ J : ℝ → ℝ} {L t : ℝ}

theorem Envelope.measured {a : Preparation} {u : ℝ} (x : Zone a u 1)
    (g : Gradient a.p L) (h : t ∈ Icc 0 10)
    (e : Envelope P σ) (c : Occupation θ) (j : Overlap P θ J) :
    |returnPower P θ (Gross.phase x 2 t)| ≤ 8.4e22 * L * σ.real univ * stock θ := by
  rw [returnPower,Gross.phase_eq x 2 h,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity)]
  change |(10^20*(1:ℝ)) * (∫ v, heating mass P θ (shellK mass v)
    ∂(x.control.profile h).law) / 10^20| ≤ _
  rw [← (x.control.profile h).mean_eq,mul_one,mul_div_cancel_left₀ _ (by norm_num)]
  exact e.price _ le_rfl (g.law x h) g.positive.le c j

theorem Envelope.scaled {a : Preparation} {u : ℝ} (x : Zone a u 1)
    (g : Gradient a.p L) (h : t ∈ Icc 0 10)
    (e : Envelope P σ) (c : Occupation θ) (j : Overlap P θ J)
    {W b : ℝ} (p : 0 < b) (w : σ.real univ ≤ W) :
    b * |returnPower (radiation b P) (light b 1 θ) (Gross.phase x 2 t)| ≤
      8.4e22 * L * W * stock (light b 1 θ) := by
  rw [Similarity.returned p,Similarity.energy p,one_mul,one_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have v := e.measured x g h c j
  have l := g.positive
  have q := c.stock_nonneg
  have m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w
    (show 0 ≤ 8.4e22*L by positivity)) q
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (v.trans m)
    (sq_nonneg _)) p.le) (le_of_eq (by ring))

end Doppler

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
