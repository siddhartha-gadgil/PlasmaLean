/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermReal
public import PlasmaLean.Design.CircularShellAction

/-! # Complex angular labels for an arbitrary meridional period -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

theorem affine_lift {h : Label} {c β : ℝ} (ha : AnalyticOnNhd ℝ h univ)
    (pa : ∀ x y, h (x+2*π,y) = h (x,y)+2*π*β)
    (pu : ∀ x y, h (x,y+2*π) = h (x,y)+2*π*c) :
    ∃ l : Labels, ∃ s : ℝ, 0 < s ∧ l.Smooth s ∧ l.real ∧ l.X = Prod.fst ∧
      l.b = β ∧ ∀ z, l.W (embedPoint z) = (h z : ℂ) := by
  let g : Label := fun z => h z - z.1*β
  have ag : AnalyticOnNhd ℝ g univ := fun z hz =>
    (ha z hz).sub (analyticAt_fst.mul analyticAt_const)
  obtain ⟨l,s,ps,sm,re,id,zero,eq⟩ := analytic_lift (c := c) ag
    (fun x y => by simp only [g,pa]; ring) (fun x y => by simp only [g,pu]; ring)
    periodic_complexification
  let k : Labels := ⟨l.X,fun z => l.W z + z.1*β,β,l.c⟩
  have val (z) : k.W (embedPoint z) = (h z : ℂ) := by simp only [k,eq]; simp [g,embedPoint]
  refine ⟨k,s,ps,?_,?_,id,rfl,val⟩
  · refine ⟨sm.x,fun z hz => (sm.w z hz).add (contDiffAt_fst.mul contDiffAt_const),
      sm.xa,sm.xu,?_,?_⟩
    · intro x y
      simp only [k,sm.wa,zero]
      ring
    intro x y
    simp only [k,sm.wu]
    ring
  refine ⟨re.1,?_⟩
  intro x y
  change (k.W (embedPoint (x,y))).im = 0
  rw [val,Complex.ofReal_im]

end PlasmaLean.Circular.CoilControl.Newton
