/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTransportSecond

/-! # Reality of the two corrections for real data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace Sources.Valid
variable {p : Scale} {b : Sources} (h : b.Valid p)
include h

theorem reality (e : RealTrace b.E) (t : RealTrace b.T) (q : RealTrace b.Q) :
    RealTrace (b.v p.ω) ∧ (b.beta p.ω).im = 0 ∧ (b.kappa p.ω).im = 0 ∧
      RealTrace (b.xi p.ω) := by
  have realv : RealTrace (b.v p.ω) := by
    apply h.energy.2.2.1
    intro x y
    simp [Sources.first,e x y,mean_real e]
  have realraw : RealTrace (b.raw p.ω) := by
    intro x y
    have re := partial_real (sub_pos.mpr p.mid) h.energy.1 realv x y
    simp [Sources.raw,Sources.va,Complex.mul_im,t x y,q x y,re]
  have reβ : (b.beta p.ω).im = 0 := by
    simp [Sources.beta,Complex.div_im,mean_real realraw,mean_real q]
  refine ⟨realv,reβ,?_,h.winding.2.2.1 ?_⟩
  · simp [Sources.kappa,Complex.mul_im,mean_real e,reβ]
  · intro x y
    simp [Sources.second,Complex.mul_im,realraw x y,q x y,reβ]

end Sources.Valid

end PlasmaLean.Circular.CoilControl.Newton
