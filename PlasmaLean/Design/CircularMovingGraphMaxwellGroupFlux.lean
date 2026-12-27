/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupSpeed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # The Fourier Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

open scoped ContDiff Classical

def cut (χ : Space → ℝ) (u : State) : State :=
  if h : MemLp (fun x => χ x • u x) 2 volume then h.toLp _ else 0

theorem cut_ae {χ : Space → ℝ} (c : Continuous χ) (k : HasCompactSupport χ) (u : State) :
    ∀ᵐ x, cut χ u x = χ x • u x := by
  rw [cut,dite_eq_left (mem_cut c k u)]
  exact (mem_cut c k u).coeFn_toLp

theorem cut_graph {χ : Space → ℝ} (c : ContDiff ℝ ∞ χ) (k : HasCompactSupport χ)
    {u v : State} (h : Graph u v) :
    Graph (cut χ u) (cut χ v + (mem_grad c k u).toLp _) := by
  apply graph_of_tests
  intro φ
  let ψ : Test := (show HasCompactSupport (fun x => χ x • φ x) from k.smul_right).toSchwartzMap
    (c.smul (φ.smooth ⊤))
  have p : inner ℂ (ψ.toLp 2 volume) v + inner ℂ ((curls ψ).toLp 2 volume) u = 0 :=
    (add_comm _ _).trans ((schwartz_graph ψ).skew_pair h)
  rw [L2.inner_def,L2.inner_def,← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)] at p ⊢
  refine Eq.trans (integral_congr_ae ?_) p
  filter_upwards [cut_ae c.continuous k u,cut_ae c.continuous k v,(mem_grad c k u).coeFn_toLp,
    Lp.coeFn_add (cut χ v) ((mem_grad c k u).toLp _),
    φ.coeFn_toLp (p:=2) (by norm_num), ψ.coeFn_toLp (p:=2) (by norm_num),
    (curls φ).coeFn_toLp (p:=2) (by norm_num),
    (curls ψ).coeFn_toLp (p:=2) (by norm_num)] with x a b d e f j r s
  have w (y) : ψ y = χ y • φ y := rfl
  rw [e,Pi.add_apply,a,b,d,f,j,r,s,curls_mul φ ψ c w,w,inner_add_right,inner_add_left,
    ← Complex.coe_smul,← Complex.coe_smul,← Complex.coe_smul,← Complex.coe_smul,
    inner_smul_left,inner_smul_left,inner_smul_right,inner_smul_right,
    symm,Complex.conj_ofReal]
  abel

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
