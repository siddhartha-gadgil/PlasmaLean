/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSurvivorStrict
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalClock

/-! # Surviving mass equals the unused fuel fraction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract Fields Real
open scoped NNReal RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace Kernel.Zone

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

open Selection

theorem fuel_mass (h : t ∈ Icc 0 10) :
    mass (law a.ht) z.u t + 2*z.s.burn t = 1 := by
  rcases h.1.eq_or_lt with e|pt
  · simp [← e,mass_zero z.d,z.s.zb]
  let f := fun s => mass (law a.ht) z.u s + 2*z.s.burn s
  have sub : Icc 0 t ⊆ Icc 0 10 := Icc_subset_Icc_right h.2
  have cf : ContinuousOn f (Icc 0 t) :=
    ((mass_continuous z.d).mono sub).add (continuousOn_const.mul (fun s hs =>
      (z.s.db s (sub hs)).continuousAt.continuousWithinAt))
  have df (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt f 0 s := by
    have ho : s ∈ Ioo 0 10 := ⟨hs.1,hs.2.trans_le h.2⟩
    convert (mass_deriv z.d ho).add
      ((z.s.db s (Ioo_subset_Icc_self ho)).const_mul 2) using 1
    change 0 = -(0.01*N/2)*activity _ _ _ _ _ _ +
      2*(0.01*N/4*activity (law a.ht) (law a.ht) (kernel c a.θ) z.u z.v s)
    ring
  obtain ⟨_,_,e⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) pt cf df
  have j := (eq_div_iff (sub_pos.mpr pt).ne').mp e
  simp only [f,mass_zero z.d,z.s.zb] at j
  linarith only [j]

theorem fuel_mass_other (h : t ∈ Icc 0 10) :
    mass (law a.ht) z.v t + 2*z.s.burn t = 1 := by
  rw [mass_flip z.d h,z.fuel_mass h]

end Kernel.Zone

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
