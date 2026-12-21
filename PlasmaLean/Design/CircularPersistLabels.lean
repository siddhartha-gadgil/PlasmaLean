/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistAnnulus

/-! # Analytic global inversion of a winding label -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

open PlasmaLean.Circular.CoilControl.Newton

theorem labels {K B : Plane → Space} {t x r b : ℝ} (a : WindingTrace K B t x r b) :
    ∃ g : Plane → ℝ, AnalyticOnNhd ℝ g univ ∧ (∀ q : Plane, a.A (g q,q.2) = q.1) ∧
      (∀ q : Plane, g (a.A q,q.2) = q.1) := by
  have pos (q : Plane) : 0 < fderiv ℝ a.A q (1,0) :=
    lt_of_lt_of_le (by norm_num) (a.jac q).1
  have mono (u : ℝ) : StrictMono (fun y => a.A (y,u)) := by
    apply strictMono_of_deriv_pos
    intro y
    have d := (a.aa (y,u) (mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_id' y).prodMk (hasDerivAt_const y u))
    exact d.deriv.symm ▸ pos (y,u)
  have onto (q : Plane) : ∃ y, a.A (y,q.2) = q.1 :=
    degree_one (g := fun y => a.A (y,q.2)) two_pi_pos
      (a.aa.continuous.comp (continuous_id.prodMk continuous_const)) (fun y => a.px y q.2) q.1
  choose g hg using onto
  have rev (q : Plane) : g (a.A q,q.2) = q.1 :=
    (mono q.2).injective (hg (a.A q,q.2))
  refine ⟨g,?_,hg,rev⟩
  let C := fun y : Plane => (a.A y,y.2)
  intro q _
  let p := (g q,q.2)
  have eq : C p = q := Prod.ext (hg q) rfl
  have an := a.aa p (mem_univ _)
  have det : (fderiv ℝ C p).det ≠ 0 := by
    have d := an.differentiableAt.hasFDerivAt.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    unfold C
    rw [plane_det_formula,d.fderiv]
    simpa using (pos p).ne'
  obtain ⟨D,ad,_,right⟩ := inverse_chart (C := C) (an.prod analyticAt_snd) det
  rw [eq] at ad right
  apply (analyticAt_fst.comp ad).congr
  filter_upwards [right] with z hz
  exact (rev (D z)).symm.trans (congrArg g hz)

end PlasmaLean.Circular.Construction.Flow.Persist
