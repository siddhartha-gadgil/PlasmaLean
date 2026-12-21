/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMetricBranch
public import Mathlib.Analysis.RCLike.Sqrt

/-! # Complex extension of the positive metric branch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

structure ComplexMetric where
  a : Angular
  b : Angular
  c : Angular
  e : Angular

namespace ComplexMetric
variable (f : ComplexMetric)

def det (z : Angles) := f.a z * f.c z - f.b z ^ 2
def level (t : ℂ) (z : Angles) := f.e z + 2*t
def disc (t : ℂ) (z : Angles) (p : ℂ) := f.c z * f.level t z - f.det z * p^2
def root (t : ℂ) (z : Angles) (p : ℂ) := Complex.sqrt (f.disc t z p)

def H (t : ℂ) (z w : Angles) :=
  (f.b (w.1,z.2)*w.2 - f.root t (w.1,z.2) w.2) / f.c (w.1,z.2)
def V (t : ℂ) (z w : Angles) :=
  (f.b (w.1,z.2) + f.det (w.1,z.2)*w.2 / f.root t (w.1,z.2) w.2) / f.c (w.1,z.2)

def Extends (g : MetricData) :=
  ∀ z, f.a (embedPoint z) = g.a z ∧ f.b (embedPoint z) = g.b z ∧
    f.c (embedPoint z) = g.c z ∧ f.e (embedPoint z) = g.e z

theorem restrict_root {g : MetricData} (h : f.Extends g) (t : ℝ) (z : ℝ × ℝ) (p : ℝ)
    (hd : 0 < g.disc t z p) : f.root t (embedPoint z) p = g.root t z p := by
  obtain ⟨a,b,c,e⟩ := h z
  have d : f.disc t (embedPoint z) p = (g.disc t z p : ℂ) := by
    simp [disc,level,det,a,b,c,e,MetricData.disc,MetricData.level,MetricData.det]
  rw [root,d,Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hd.le)]
  rfl

theorem restrict {g : MetricData} (h : f.Extends g) (t : ℝ) (z : ℝ × ℝ) (x p : ℂ)
    (hx : x.im = 0) (hp : p.im = 0) (hd : 0 < g.disc t (x.re,z.2) p.re) :
    (f.H t (embedPoint z) (x,p)).re = g.H t (x.re,z.2) p.re ∧
    (f.V t (embedPoint z) (x,p)).re = g.V t (x.re,z.2) p.re := by
  let y := (x.re,z.2)
  have eq : (x,(embedPoint z).2) = embedPoint y :=
    Prod.ext (Complex.ext rfl hx) rfl
  have cast : p = (p.re : ℂ) := Complex.ext rfl hp
  obtain ⟨a,b,c,_⟩ := h y
  have r : f.root t (embedPoint y) p = (g.root t y p.re : ℂ) :=
    (congrArg (f.root t (embedPoint y)) cast).trans (f.restrict_root h t y p.re hd)
  have hc : f.H t (embedPoint z) (x,p) = (g.H t y p.re : ℂ) := by
    simp only [H,eq,b,c,r,MetricData.H]
    push_cast
    rw [← cast]
  have vc : f.V t (embedPoint z) (x,p) = (g.V t y p.re : ℂ) := by
    simp only [V,eq,b,c,r,det,a,MetricData.V,MetricData.det]
    push_cast
    rw [← cast]
  rw [hc,vc]
  exact ⟨rfl,rfl⟩

end ComplexMetric
end PlasmaLean.Circular.CoilControl.Newton
