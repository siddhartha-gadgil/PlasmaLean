/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMetricFibre
public import PlasmaLean.Design.CircularMetricDeriv

/-! # Closed real momentum domain for the quadratic branch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace MetricData

def Bounds.domain {g : MetricData} {t B l L r : ℝ} (h : g.Bounds t B l L)
    (hr : 0 < r) (hb : 0 < B) (hl : 0 < l) :
    Domain (g.H t) (g.V t) (l/B^3) (L/r^3) := by
  have cd : Continuous g.det := (h.ca.mul h.cc).sub (h.cb.pow 2)
  have cl : Continuous (g.level t) := h.ce.add continuous_const
  have ds : Continuous (fun w : Phase => g.disc t w.1 w.2) :=
    ((h.cc.comp continuous_fst).mul (cl.comp continuous_fst)).sub
      ((cd.comp continuous_fst).mul (continuous_snd.pow 2))
  have rt : Continuous (fun w : Phase => g.root t w.1 w.2) := ds.sqrt
  have pos (z p) (hp : (z,p) ∈ g.safe t r) : 0 < g.disc t z p :=
    lt_of_lt_of_le (by positivity : 0 < r^2) hp
  refine ⟨g.safe t r,isClosed_le continuous_const ds,?_,?_,h.segment,?_,?_⟩
  · intro w _
    apply ContinuousAt.continuousWithinAt
    exact ((((h.cb.comp continuous_fst).mul continuous_snd).sub rt).continuousAt).div
      (h.cc.comp continuous_fst).continuousAt (h.pos w.1).ne'
  · intro w hw
    apply ContinuousAt.continuousWithinAt
    have pc := (h.pos w.1).ne'
    have pr : g.root t w.1 w.2 ≠ 0 := (Real.sqrt_pos.mpr (pos _ _ hw)).ne'
    exact ((h.cb.comp continuous_fst).continuousAt.add
      ((((cd.comp continuous_fst).mul continuous_snd).continuousAt).div rt.continuousAt pr)).div
        (h.cc.comp continuous_fst).continuousAt pc
  · exact fun z p hp => (g.derivatives (h.pos z) (pos z p hp)).1
  · exact fun z p hp => ⟨_,(g.derivatives (h.pos z) (pos z p hp)).2,h.range hr hb hl hp⟩

end MetricData

end PlasmaLean.Circular.CoilControl.Newton
