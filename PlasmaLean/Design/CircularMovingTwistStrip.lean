/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFullTube

/-! # Uniform positivity of the twist on a common complex strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric JetData Setup
open scoped Interval

namespace MetricSheet
variable {t m M β : ℝ} {S T : MetricSheet t m M β} {z w : Angles}
    {q : Plan} {x y D A B J Q : ℝ}



variable {N μ r C s δ E : ℝ}

theorem SampleBounds.twist_strip (b : SampleBounds N μ r C)
    (sp : S.Periodic) (h : ∀ z ∈ strip s, S.SampleAt N μ z) : StripFunction s C S.twistCoef := by
  have ctl (z : Angles) (hz : z ∈ strip s) :=
    b.control (z := z) (w := (z.1,0)) (j := 1) (h z hz) (by simpa using b.pr.le)
      (by simpa using b.pr.le)
  have eq : S.twistCoef = fun z => S.bend z (z.1,0) := by
    funext z
    simp [twistCoef,bend,rootAt,ComplexMetric.Q,ComplexMetric.level]
  have per (u v : ℂ) :
      S.twistCoef (u+2*π,v) = S.twistCoef (u,v) ∧
      S.twistCoef (u,v+2*π) = S.twistCoef (u,v) := by
    obtain ⟨a,i⟩ := sp.f.per S.f.a (by simp) u v
    obtain ⟨c,j⟩ := sp.f.per S.f.b (by simp) u v
    obtain ⟨d,k⟩ := sp.f.per S.f.c (by simp) u v
    obtain ⟨e,l⟩ := sp.f.per S.f.e (by simp) u v
    obtain ⟨p,q⟩ := sp.P u v
    simp [twistCoef,rootAt,ComplexMetric.root,ComplexMetric.disc,ComplexMetric.det,
      ComplexMetric.level,a,i,c,j,d,k,e,l,p,q]
  refine ⟨?_,?_,fun u v => (per u v).1,fun u v => (per u v).2⟩
  · intro z hz
    rw [eq]
    exact (HolAt.along (p := z) (Z := id) (W := fun w : Angles => (w.1,0))
      (ctl z hz).1 (by fun_prop) (by fun_prop)).2.2
  · intro z hz
    rw [eq]
    simpa using (ctl z hz).2.2.2

theorem SampleBounds.twist_width (b : SampleBounds N μ r C) (ps : 0 < s)
    (pd : 0 < δ) (pe : 0 < E) :
    ∃ w : ℝ, 0 < w ∧ w ≤ s ∧ ∀ {t m M β : ℝ} (S : MetricSheet t m M β),
      S.g.RealBounds S.F δ E → t ∈ Icc (0:ℝ) 1 → S.Periodic →
      (∀ z ∈ strip s, S.SampleAt N μ z) →
      ∀ z ∈ strip w, MetricData.RealBounds.lower δ E / 2 ≤ (S.twistCoef z).re := by
  have pm : 0 < MetricData.RealBounds.lower δ E := by unfold MetricData.RealBounds.lower; positivity
  obtain ⟨w,pw,le,h⟩ := StripFunction.positive_width ps pm b.pc.le
  refine ⟨w,pw,le,?_⟩
  intro t m M β S real ht per sample
  exact h _ (b.twist_strip per sample) (central_lower real pd pe ht)

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
