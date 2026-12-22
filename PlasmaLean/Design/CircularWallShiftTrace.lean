/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallVacuumPair

/-! # Transporting a winding trace to straight coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


open Filter Topology Module
open scoped RealInnerProductSpace

theorem shift_trace {K B : Map3} {t x r b : ℝ} (tr : WindingTrace K B t x r b)
    (ak : AnalyticOnNhd ℝ K univ) (pr : 0 < r) {g : Label} (ag : AnalyticOnNhd ℝ g univ)
    (right : ∀ q : Plane, tr.A (g q,q.2) = q.1)
    (left : ∀ q : Plane, g (tr.A q,q.2) = q.1) :
    ∃ a : WindingTrace (K ∘ relabel g) (B ∘ relabel g) t x r b,
      a.X = tr.X ∘ relabel g := by
  have px (s u) : g (s+2*π,u) = g (s,u)+2*π := by
    have e := left (g (s,u)+2*π,u)
    rw [tr.px,right (s,u)] at e
    exact e
  have pu (s u) : g (s,u+2*π) = g (s,u) := by
    have e := left (g (s,u),u+2*π)
    rw [tr.pu,right (s,u)] at e
    exact e
  have ar (q : Plane) : AnalyticAt ℝ (relabel g) q := (ag q trivial).prod analyticAt_snd
  have fst (q : Plane) : fderiv ℝ Prod.fst q = ContinuousLinearMap.fst ℝ ℝ ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fderiv
  refine ⟨{
    F := tr.F ∘ relabel g
    A := Prod.fst
    X := tr.X ∘ relabel g
    c := tr.c
    af := fun q _ => (tr.af _ trivial).comp (ar q)
    aa := fun _ _ => analyticAt_fst
    ax := fun q _ => (tr.ax _ trivial).comp (ar q)
    fx := fun s u => by simp [relabel,px,tr.fx]
    fu := fun s u => by simp [relabel,pu,tr.fu]
    px := fun _ _ => rfl
    pu := fun _ _ => rfl
    jac := ?_
    xa := fun s u => by simp [relabel,px,tr.xa]
    xu := fun s u => by simp [relabel,pu,tr.xu]
    dual := ?_
    jump := fun q => tr.jump (relabel g q)
    flow := ?_ },rfl⟩
  · intro q
    rw [fst]
    change (1:ℝ) ∈ Icc (1/2) 2
    norm_num
  · intro q v
    rw [fderiv_comp q (ak _ trivial).differentiableAt (ar q).differentiableAt,
      fderiv_comp q (tr.af _ trivial).differentiableAt (ar q).differentiableAt]
    exact tr.dual _ _
  · intro q
    obtain ⟨w,pw,v⟩ := straight tr pr ak ag right q
    refine ⟨x*w,w,pw,?_,by rw [fst]; rfl⟩
    rw [show ((x*w,w):Plane) = w • (x,1) by ext <;> simp [mul_comm],
      map_smul,v,smul_inv_smul₀ (pr.trans_le pw).ne']
    rfl

end PlasmaLean.Circular.Construction.Flow.Persist
