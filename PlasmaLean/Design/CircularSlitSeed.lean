/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitBase
public import PlasmaLean.Design.CircularMetricEnergy

/-! # Exact vanishing of the real seed residuals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

namespace ComplexMetric

theorem real_balance {f : ComplexMetric} {g : MetricData} (ext : f.Extends g) (reg : g.Regular)
    {z : ℝ × ℝ} {p q ω : ℝ} {v : State5} (x : v.1 = (z.1:ℂ)) (j : v.2.2.1 = 1)
    (u : v.2.1 = 0) (w : v.2.2.2.2 = (p:ℂ)) (y : v.2.2.2.1 = (q:ℂ))
    (en : g.energy z p q = g.e z) (az : 0 < g.b z*p + g.c z*q)
    (vel : g.a z*p + g.b z*q = ω*(g.b z*p + g.c z*q)) :
    JetData.energy (f.H 0 (embedPoint z)) v = 0 ∧
    JetData.winding ω (f.V 0 (embedPoint z)) v = 0 := by
  have en0 : g.energy z p q = g.level 0 z := by simpa [MetricData.level] using en
  obtain ⟨_,hd,_,h,r⟩ := g.branch_of_energy (reg.pos z) en0 az
  rw [vel,mul_div_cancel_right₀ _ az.ne'] at r
  have root0 := f.restrict_root ext 0 z p hd
  rw [Complex.ofReal_zero] at root0
  obtain ⟨a,b,c,_⟩ := ext z
  have he : f.H 0 (embedPoint z) (z.1,p) = (g.H 0 z p : ℂ) := by
    change (f.b (embedPoint z)*p - f.root 0 (embedPoint z) p) / f.c (embedPoint z) = _
    simp [b,c,root0,MetricData.H]
  have ve : f.V 0 (embedPoint z) (z.1,p) = (g.V 0 z p : ℂ) := by
    change (f.b (embedPoint z) + f.det (embedPoint z)*p / f.root 0 (embedPoint z) p) /
      f.c (embedPoint z) = _
    simp [det,a,b,c,root0,MetricData.V,MetricData.det]
  simp [JetData.energy,JetData.winding,x,j,u,w,y,he,ve,h,r]

end ComplexMetric
end PlasmaLean.Circular.CoilControl.Newton
