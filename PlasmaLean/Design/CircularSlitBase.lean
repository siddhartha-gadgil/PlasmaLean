/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitControl

/-! # The real seed lies inside the positive slit domain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

open Filter Topology
namespace ComplexMetric

theorem base {f : ComplexMetric} {g : MetricData} (ext : f.Extends g) (reg : g.Regular)
    {z : ℝ × ℝ} {p : ℝ} {v : State5} (x : v.1 = (z.1:ℂ)) (j : v.2.2.1 = 1)
    (w : v.2.2.2.2 = (p:ℂ)) (hd : 0 < g.disc 0 z p)
    (hol : ∀ F ∈ ({f.a,f.b,f.c,f.e} : Set Angular),
      ∀ᶠ y in 𝓝 (embedPoint z), DifferentiableAt ℂ F y) :
    (∀ᶠ y : Point in 𝓝 ((0:ℂ),embedPoint z,v), f.Good y.1 y.2.1 (Setup.position y.2.2)) ∧
    0 < (f.curvature 0 (embedPoint z) v).re := by
  let o : Point := (0,embedPoint z,v)
  let U (y : Point) : Angles := (y.2.2.1,y.2.1.2)
  have ux : U o = embedPoint z := Prod.ext x rfl
  have vp : Setup.momentum v = (p:ℂ) := by rw [Setup.momentum,w,j,div_one]
  obtain ⟨a,b,c,e⟩ := ext z
  have d : f.disc 0 (embedPoint z) p = (g.disc 0 z p : ℂ) := by
    simp [disc,level,det,a,b,c,e,MetricData.disc,MetricData.level,MetricData.det]
  constructor
  · have cu : ContinuousAt U o := by unfold U; fun_prop
    have near (F) (m : F ∈ ({f.a,f.b,f.c,f.e} : Set Angular)) :
        ∀ᶠ y in 𝓝 o, DifferentiableAt ℂ F (U y) :=
      cu.tendsto.eventually (by rw [ux]; exact hol F m)
    have ca := near f.a (by simp)
    have cb := near f.b (by simp)
    have cc := near f.c (by simp)
    have ce := near f.e (by simp)
    have fc := cc.self_of_nhds.continuousAt.comp cu
    have nz : f.c (U o) ≠ 0 := by rw [ux,c]; exact_mod_cast (reg.pos z).ne'
    have cp : ContinuousAt (fun y : Point => Setup.momentum y.2.2) o :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (show v.2.2.1 ≠ 0 by rw [j]; norm_num)
    have cd : ContinuousAt (fun y : Point => f.disc y.1 (U y) (Setup.momentum y.2.2)) o :=
      (fc.mul ((ce.self_of_nhds.continuousAt.comp cu).add (continuousAt_const.mul
        continuousAt_fst))).sub ((((ca.self_of_nhds.continuousAt.comp cu).mul fc).sub
          ((cb.self_of_nhds.continuousAt.comp cu).pow 2)).mul (cp.pow 2))
    have slit : f.disc 0 (U o) (Setup.momentum v) ∈ Complex.slitPlane := by
      rw [ux,vp,d,Complex.ofReal_mem_slitPlane]
      exact hd
    filter_upwards [ca,cb,cc,ce,fc.eventually_ne nz,
      cd.eventually (Complex.isOpen_slitPlane.eventually_mem slit)] with y ya yb yc ye yn ys
    exact ⟨ya,yb,yc,ye,yn,ys⟩
  · have r := f.restrict_root ext 0 z p hd
    rw [Complex.ofReal_zero] at r
    have h : f.curvature 0 (embedPoint z) v = (g.Q 0 z p : ℂ) := by
      change f.det (U o) * f.level 0 (U o) / f.root 0 (U o) (Setup.momentum v) ^ 3 /
        v.2.2.1 ^ 2 = _
      simp [ux,vp,j,r,det,level,a,b,c,e,MetricData.Q,MetricData.det,MetricData.level]
    rw [h,Complex.ofReal_re,MetricData.Q]
    have pe : 0 < g.level 0 z := by simpa [MetricData.level] using reg.pe z
    exact div_pos (mul_pos (reg.pd z) pe) (pow_pos (Real.sqrt_pos.mpr hd) 3)

end ComplexMetric
end PlasmaLean.Circular.CoilControl.Newton
