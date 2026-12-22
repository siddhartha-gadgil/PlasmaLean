/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTwist
public import PlasmaLean.Design.CircularMovingNarrowReal
public import PlasmaLean.Design.CircularMovingTubeHolTube

/-! # Uniform control of the pressure functions off the central graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric JetData
open scoped Interval

namespace MetricSheet

open Setup

variable {t m M β N μ r C D A B J Q x y L δ E : ℝ} {q : Plan} {S T : MetricSheet t m M β}

theorem central_lower (real : S.g.RealBounds S.F δ E) (pd : 0 < δ) (pe : 0 < E)
    (ht : t ∈ Icc (0:ℝ) 1) (p : ℝ × ℝ) :
    MetricData.RealBounds.lower δ E ≤ (S.twistCoef (embedPoint p)).re := by
  have safe : (p,fderiv ℝ S.F p (1,0)) ∈ S.g.safe t δ := by
    apply (real.margin p).trans
    unfold MetricData.disc MetricData.level
    linarith [mul_nonneg (real.pos p).le ht.1]
  rw [S.twist_real p ((sq_pos_of_pos pd).trans_le safe),Complex.ofReal_re]
  exact ((real.bounds pd pe ht).range pd (by positivity) (by positivity) safe).1

theorem SampleBounds.near (b : SampleBounds N μ r C) {z w : Angles} {j : ℂ}
    (h : S.SampleAt N μ (w.1,z.2)) (hp : ‖w.2‖ ≤ r) (hj : ‖j-1‖ ≤ r) :
    ‖S.bend z w/j^2 - S.twistCoef (w.1,z.2)‖ ≤ C * max ‖w.2‖ ‖j-1‖ := by
  have z₀ : ‖(0:ℂ)‖ ≤ r := by simpa using b.pr.le
  have j₀ : ‖(1:ℂ)-1‖ ≤ r := by simpa using b.pr.le
  have e := b.lip _ (h.mem hp hj) _ (h.mem z₀ j₀)
  rw [S.outputs,S.sample_dist] at e
  have eq : (Sample.outputs (S.sample (w.1,z.2) 0 1)).2.2 = S.twistCoef (w.1,z.2) := by
    simp [Sample.outputs,sample,packet,Sample.root,Sample.disc,Sample.shifted,Packet.level,
      Packet.det,Packet.mom,twistCoef,rootAt,ComplexMetric.root,ComplexMetric.det,
      ComplexMetric.level,ComplexMetric.disc]
  rw [← eq]
  exact (norm_snd_le _).trans ((norm_snd_le _).trans e)

theorem SampleBounds.lower (b : SampleBounds N μ r C) (d : S.Comparison T q x y D A B J Q)
    {z : Angles} {v : State5} {u : ℂ} {a : ℝ}
    (h : S.SampleAt N μ (v.1,z.2)) (k : T.SampleAt N μ (v.1,z.2))
    (hp : ‖momentum v‖ ≤ a) (hj : ‖v.2.2.1-1‖ ≤ a) (ar : a ≤ r) (hz : u ∈ ball (0:ℂ) 4)
    (le : ‖T.sample (v.1,z.2) 0 1 - S.sample (v.1,z.2) 0 1‖ ≤ (x-y)*L)
    (low : q.m + C*a + 81*(C*L*D) ≤ (S.twistCoef (v.1,z.2)).re) :
    q.m ≤ (d.pair.setup.twist u z v).re := by
  have one := (b.twist d h k (hp.trans ar) (hj.trans ar) hz le).1
  have two := (b.near (z := z) (w := position v) h (hp.trans ar) (hj.trans ar)).trans
    (mul_le_mul_of_nonneg_left (max_le hp hj) b.pc.le)
  have l := (Complex.abs_re_le_norm _).trans one
  have g := (Complex.abs_re_le_norm _).trans two
  rw [Complex.sub_re] at l g
  change |(S.bend z (position v)/v.2.2.1^2).re - (S.twistCoef (v.1,z.2)).re| ≤ _ at g
  linarith [(abs_le.mp l).1,(abs_le.mp g).1]

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
