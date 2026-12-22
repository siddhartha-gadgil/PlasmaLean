/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistPeriods

/-! # A straight immersed seed from a winding trace with zero meridional period -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

theorem straight_seed {R z : ℝ → ℝ → ℝ} {B : Plane → Space} {t x r : ℝ}
    (a : WindingTrace (torusMap R z) B t x r 0) (pr : 0 < r)
    (ak : AnalyticOnNhd ℝ (torusMap R z) univ) (i : EmbeddedTorus R z) :
    ∃ g : Plane → ℝ, AnalyticOnNhd ℝ g univ ∧ (∀ q : Plane, a.A (g q,q.2) = q.1) ∧
      (∀ q : Plane, g (a.A q,q.2) = q.1) ∧
      Nonempty (ImmersedSeed (torusMap R z ∘ relabel g) (a.X ∘ relabel g) x) := by
  obtain ⟨g,ag,right,left⟩ := labels a
  obtain ⟨px,pu⟩ := label_periods a right left
  have ar (q : Plane) : AnalyticAt ℝ (relabel g) q := (ag q trivial).prod analyticAt_snd
  refine ⟨g,ag,right,left,⟨{
    ak := fun q _ => (ak _ trivial).comp (ar q)
    imm := ?_
    kx := ?_
    ku := ?_
    F := a.F ∘ relabel g
    c := a.c
    af := fun q _ => (a.af _ trivial).comp (ar q)
    fx := ?_
    fu := ?_
    vel := ?_
    pot := ?_ }⟩⟩
  · intro q
    rw [fderiv_comp q (ak _ trivial).differentiableAt (ar q).differentiableAt]
    apply (i.immersion _).comp
    have rev : DifferentiableAt ℝ (relabel a.A) (relabel g q) :=
      ((a.aa _ trivial).prod analyticAt_snd).differentiableAt
    have eq : relabel a.A ∘ relabel g = id := by
      funext u
      exact Prod.ext (right u) rfl
    have h := fderiv_comp q rev (ar q).differentiableAt
    rw [eq,fderiv_id] at h
    exact Function.LeftInverse.injective (g := fderiv ℝ (relabel a.A) (relabel g q))
      (fun v => DFunLike.congr_fun h.symm v)
  · intro s u
    simp only [Function.comp_apply,relabel,px]
    simpa [Prod.mk_add_mk] using i.periodicTorus.torusMap_add_θ (g (s,u),u)
  · intro s u
    simp only [Function.comp_apply,relabel,pu]
    simpa [Prod.mk_add_mk] using i.periodicTorus.torusMap_add_φ (g (s,u),u)
  · intro s u
    simp [relabel,px,a.fx]
  · intro s u
    simp [relabel,pu,a.fu]
  · intro q
    obtain ⟨w,pw,v⟩ := straight a pr ak ag right q
    exact ⟨w⁻¹,inv_pos.mpr (pr.trans_le pw),v⟩
  · intro q v
    rw [fderiv_comp q (ak _ trivial).differentiableAt (ar q).differentiableAt,
      fderiv_comp q (a.af _ trivial).differentiableAt (ar q).differentiableAt]
    exact a.dual _ _

end Persist

end PlasmaLean.Circular.Construction.Flow
