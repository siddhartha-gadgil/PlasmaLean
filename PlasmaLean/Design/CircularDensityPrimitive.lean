/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularDensityGerm
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # A periodic vertical primitive of the preserved density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology MeasureTheory Real

namespace PreservedDensity
variable {T : Plane → Plane} (D : PreservedDensity T)

def vertical (x : Plane) := ∫ t in (3:ℝ)..x.2, D.ρ (x.1,t)

theorem vertical_diff {x : Plane} (hx : x ∈ actionStrip) :
    DifferentiableAt ℝ D.vertical x := by
  let F (y : Plane) (t : ℝ) := D.ρ (y.1,(y.2-3)*t+3)
  have eq : D.vertical = fun y => (y.2-3) * ∫ t in Ioc (0:ℝ) 1, F y t := by
    funext y
    simpa only [vertical,F,mul_zero,zero_add,mul_one,sub_add_cancel,smul_eq_mul,
      intervalIntegral.integral_of_le zero_le_one] using
      (intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
        (fun t => D.ρ (y.1,t)) (y.2-3) 3).symm
  have reg : ContDiffOn ℝ 1 (Function.uncurry F) (actionStrip ×ˢ Icc (0:ℝ) 1) := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    have mem : (y.1,(y.2-3)*t+3) ∈ actionStrip := by
      refine ⟨trivial,?_⟩
      rw [show (y.2-3)*t+3 = t • y.2 + (1-t) • (3:ℝ) by simp only [smul_eq_mul]; ring]
      exact (convex_Ioo (1:ℝ) 5) hy.2 (by norm_num) ht.1 (sub_nonneg.mpr ht.2) (by ring)
    exact ((D.analytic _ mem).contDiffAt.comp (y,t)
      (f := fun p : Plane × ℝ => (p.1.1,(p.1.2-3)*p.2+3)) (by fun_prop)).contDiffWithinAt
  have op : IsOpen actionStrip := isOpen_univ.prod isOpen_Ioo
  have d := hasFDerivAt_integral_of_contDiffOn (f := F) (μ := volume) (op.mem_nhds hx)
    isCompact_Icc (by rw [volume_Ioc]; exact ENNReal.ofReal_ne_top) Ioc_subset_Icc_self reg
  rw [eq]
  exact (differentiableAt_snd.sub (differentiableAt_const _)).mul d.differentiableAt

theorem vertical_deriv {x : Plane} (hx : x ∈ actionStrip) :
    fderiv ℝ D.vertical x (0,1) = D.ρ x := by
  have c : ContinuousOn (fun t => D.ρ (x.1,t)) (Ioo (1:ℝ) 5) := by
    intro t ht
    exact ((D.analytic (x.1,t) ⟨trivial,ht⟩).continuousAt.comp
      (f := fun t => (x.1,t)) (by fun_prop)).continuousWithinAt
  have sub : uIcc (3:ℝ) x.2 ⊆ Ioo 1 5 := by
    intro t ht
    rcases mem_uIcc.mp ht with h|h
    · exact ⟨lt_of_lt_of_le (by norm_num) h.1,h.2.trans_lt hx.2.2⟩
    · exact ⟨hx.2.1.trans_le h.1,lt_of_le_of_lt h.2 (by norm_num)⟩
  have ft := intervalIntegral.integral_hasDerivAt_right (c.mono sub).intervalIntegrable
    (c.stronglyMeasurableAtFilter isOpen_Ioo _ hx.2) (c.continuousAt (isOpen_Ioo.mem_nhds hx.2))
  have line : HasDerivAt (fun t : ℝ => (x.1,t)) ((0,1) : Plane) x.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have df : HasFDerivAt D.vertical (fderiv ℝ D.vertical x) (x.1,x.2) := (D.vertical_diff hx).hasFDerivAt
  have chain := df.comp_hasDerivAt x.2 line
  exact chain.unique ft

theorem primitive : ∃ B : Plane → ℝ, Function.Periodic B ((2*π,0):Plane) ∧
    ∀ x ∈ actionStrip, DifferentiableAt ℝ B x ∧ fderiv ℝ B x (0,1) = D.ρ x := by
  refine ⟨D.vertical,?_,fun _ hx => ⟨D.vertical_diff hx,D.vertical_deriv hx⟩⟩
  intro x
  simp only [vertical,Prod.fst_add,Prod.snd_add,add_zero]
  apply intervalIntegral.integral_congr
  intro t _
  simpa using D.periodic (x.1,t)

end PreservedDensity
end PlasmaLean.Circular.Construction.Flow
