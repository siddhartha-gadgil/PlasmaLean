/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitRoot

/-! # Periodicity and real traces on the slit domain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

open Real
namespace ComplexMetric

theorem Periodic.shifts {f : ComplexMetric} (h : f.Periodic) (F : Angles → Angles → ℂ)
    {t : ℂ} (mem : F ∈ ({f.H t,f.V t,f.Q t} : Set (Angles → Angles → ℂ)))
    (x y : ℂ) (v : State5) :
    F (x+2*π,y) (Setup.position (v+Setup.turn)) = F (x,y) (Setup.position v) ∧
    F (x,y+2*π) (Setup.position v) = F (x,y) (Setup.position v) := by
  obtain ⟨a,u⟩ := h.per f.a (by simp) v.1 y
  obtain ⟨b,w⟩ := h.per f.b (by simp) v.1 y
  obtain ⟨c,r⟩ := h.per f.c (by simp) v.1 y
  obtain ⟨e,d⟩ := h.per f.e (by simp) v.1 y
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
  rcases mem with rfl|rfl|rfl <;>
    simp [H,V,Q,root,disc,level,det,Setup.position,Setup.momentum,Setup.turn,a,u,b,w,c,r,e,d]

theorem real {f : ComplexMetric} {g : MetricData} (h : f.Extends g)
    {t : ℂ} {x y : ℝ} {v : State5} (good : f.Good t (x,y) (Setup.position v))
    (ht : t.im = 0) (hv : Setup.IsReal v) :
    (f.H t (x,y) (Setup.position v)).im = 0 ∧ (f.V t (x,y) (Setup.position v)).im = 0 ∧
    (f.curvature t (x,y) v).im = 0 := by
  let z := (v.1.re,y)
  let p := (Setup.momentum v).re
  have cast {w : ℂ} (hw : w.im = 0) : w = (w.re : ℂ) := Complex.ext rfl hw
  have he : (v.1,(y:ℂ)) = embedPoint z := Prod.ext (cast hv.1) rfl
  have hp : Setup.momentum v = (p:ℂ) := cast (by
    simp [Setup.momentum,Complex.div_im,hv.2.2.2.2,hv.2.2.1])
  obtain ⟨a,b,c,e⟩ := h z
  have d : f.disc t (v.1,y) (Setup.momentum v) = (g.disc t.re z p : ℂ) := by
    rw [he,hp]
    simp only [disc,level,det,a,b,c,e,MetricData.disc,MetricData.level,MetricData.det]
    push_cast
    rw [← cast ht]
  have slit : f.disc t (v.1,y) (Setup.momentum v) ∈ Complex.slitPlane := good.slit
  rw [d,Complex.ofReal_mem_slitPlane] at slit
  have r : f.root t (v.1,y) (Setup.momentum v) = (g.root t.re z p : ℂ) := by
    rw [root,d,Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr slit.le)]
    rfl
  rw [he,hp] at r
  simp only [H,V,curvature,Q,Setup.position,r,he,b,c,level,det,a,e,hp]
  simp [Complex.div_im,Complex.mul_im,ht,hv.2.2.1,pow_succ]

end ComplexMetric
end PlasmaLean.Circular.CoilControl.Newton
