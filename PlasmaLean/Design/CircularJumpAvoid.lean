/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpDirection

/-! # Persistence of the direction inequality on a compact period cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem avoid_direction {K B : Map3} {ω b x r β : ℝ}
    (h : MarkedSeed K B ω b) (tr : WindingTrace K B 0 x r β)
    (pr : 0 < r) (ne : x ≠ ω) {X : ℝ → Label} (dx : Differentiable ℝ (X 0))
    (xa : ∀ z, X 0 (tr.A z,z.2) = z.1) (ax : ∀ z, tr.A (X 0 z,z.2) = z.1)
    (ct : ∀ z : Plane, ContinuousAt (fun v : ℝ × Plane => fderiv ℝ (X v.1) v.2) (0,z)) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ {s : ℝ} (a : WindingTrace K B t x r s),
      Differentiable ℝ (X t) → (∀ z, X t (a.A z,z.2) = z.1) →
      (∀ z, a.A (X t z,z.2) = z.1) → ∀ z, ¬ ∃ l : ℝ, a.X z = l • B z := by
  let D := fun v : ℝ × Plane => fderiv ℝ (X v.1) v.2 (x,1)
  let S := Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)
  obtain ⟨c,pc,gap⟩ := jump_angle h tr pr (fun _ e => ne (equal_winding h tr e))
  have inc : {(0:ℝ)} ×ˢ S ⊆ interior {v | D v ≠ ω} := by
    rintro ⟨t,z⟩ ⟨(ht : t = 0),_⟩
    subst t
    have neq : D (0,z) ≠ ω := by
      intro e
      obtain ⟨l,el⟩ := (jump_direction h tr pr dx xa ax z).mp e
      have le := gap (X 0 z,z.2) l
      rw [el,sub_self,norm_zero] at le
      exact pc.not_ge le
    exact mem_interior_iff_mem_nhds.mpr
      (((ct z).clm_apply continuousAt_const).eventually (eventually_ne_nhds neq))
  obtain ⟨u,v,ou,_,su,sv,sub⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_Icc.prod isCompact_Icc) isOpen_interior inc
  filter_upwards [ou.mem_nhds (su (mem_singleton 0))] with t ht
  rintro s a d left right ⟨i,j⟩ e
  let y := a.A (i,j)
  have eq : D (t,y,j) = ω := (jump_direction h a pr d left right (y,j)).mpr (by
    simpa only [y,left] using e)
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos y 0
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos j 0
  rw [zero_add] at hn hm
  obtain ⟨pa,pu⟩ := jump_direction_periods a left right
  have ex : Function.Periodic (fun i => D (t,i,j-m • (2*π))) (2*π) := fun i => pa i _
  have eu : Function.Periodic (fun j => D (t,y,j)) (2*π) := fun j => pu y j
  apply (show D (t,y-n • (2*π),j-m • (2*π)) ≠ ω from interior_subset
    (sub ⟨ht,sv ⟨Ico_subset_Icc_self hn,Ico_subset_Icc_self hm⟩⟩))
  exact (ex.sub_zsmul_eq (x := y) n).trans ((eu.sub_zsmul_eq (x := j) m).trans eq)

end Persist

end PlasmaLean.Circular.Construction.Flow
