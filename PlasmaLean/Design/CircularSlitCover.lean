/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitJoint

/-! # Open control sets cover the real seed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace ComplexMetric
open Setup JetData
variable {f : ComplexMetric} {ω : ℝ}

theorem region_mono : Monotone (fun n => interior (f.region ω n)) := by
  intro n m le
  apply interior_mono
  rintro ⟨t,z,v⟩ (h : f.Control ω n t z v)
  have a : cap n ≤ cap m := by unfold cap; gcongr
  have b : (cap m)⁻¹ ≤ (cap n)⁻¹ := inv_anti₀ (by unfold cap; positivity) a
  exact ⟨h.good,h.jac,h.j.trans_le a,h.p.trans_le a,h.q.trans_le a,
    b.trans_lt h.lower,h.E.trans_le a,h.R.trans_le a⟩

theorem cover (ω : ℝ) {t : ℂ} {z : Angles} {v : State5}
    (good : ∀ᶠ y : Point in 𝓝 (t,z,v), f.Good y.1 y.2.1 (position y.2.2))
    (j : v.2.2.1 ≠ 0) (pos : 0 < (f.curvature t z v).re) :
    ∃ n, (t,z,v) ∈ interior (f.region ω n) := by
  have h := good.self_of_nhds
  have cj : ContinuousAt (fun p : Point => p.2.2.2.2.1) (t,z,v) := by fun_prop
  have cp : ContinuousAt (fun p : Point => Setup.momentum p.2.2) (t,z,v) := by
    unfold Setup.momentum
    fun_prop (disch := exact j)
  have cq := (h.joint j).2.2.continuousAt
  have ce := (h.errors j ω).1.continuousAt
  have cr := (h.errors j ω).2.continuousAt
  obtain ⟨n,lt⟩ := exists_nat_gt (max ‖v.2.2.1‖ (max ‖Setup.momentum v‖
    (max ‖f.curvature t z v‖ (max (f.curvature t z v).re⁻¹
      (max ‖energy (f.H t z) v‖ ‖winding ω (f.V t z) v‖)))))
  have lt' := lt.trans (show (n:ℝ) < cap n by unfold cap; linarith)
  simp only [max_lt_iff] at lt'
  obtain ⟨a,b,c,d,e,k⟩ := lt'
  have m : (cap n)⁻¹ < (f.curvature t z v).re := (inv_lt_comm₀ (by unfold cap; positivity) pos).mpr d
  refine ⟨n,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [good,cj.eventually_ne j,cj.norm.eventually (gt_mem_nhds a),
    cp.norm.eventually (gt_mem_nhds b),cq.norm.eventually (gt_mem_nhds c),
    (Complex.continuous_re.continuousAt.comp cq).eventually (lt_mem_nhds m),
    ce.norm.eventually (gt_mem_nhds e),cr.norm.eventually (gt_mem_nhds k)]
    with p hv hj ha hb hc hm he hk
  exact ⟨hv,hj,ha,hb,hc,hm,he,hk⟩

end ComplexMetric

end PlasmaLean.Circular.CoilControl.Newton
