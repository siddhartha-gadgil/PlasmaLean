/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAdvectionPreserved

/-! # No normal transport for fields satisfying the vacuum equations only in the cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear


variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B G F : Map3}
    {v : TraceVacuum l j A B G F} {H : Space → Space} {μ p q b : ℝ}
    {i o : CurvedFace} {U V D W : Set Space} {Ψ : Space ≃ₜ Space} {C : ℝ}

namespace MaterialPath

private theorem div_mul {φ : Space → ℝ} {Z Y : Space → Space} {x : Space}
    (c : ContDiff ℝ 1 φ) (d : ContDiff ℝ 1 Z) (e : Z =ᶠ[𝓝 x] Y) (z : fieldDiv Y x = 0) :
    fderiv ℝ φ x (Y x) = fieldDiv (φ • Z) x := by
  have h : fieldDiv Z x = 0 := by rw [fieldDiv,e.fderiv_eq]; exact z
  change _ = fieldDiv (fun y => φ y • Z y) x
  rw [fieldDiv_smul (c.differentiable one_ne_zero x) (d.differentiable one_ne_zero x),
    h,mul_zero,add_zero,QSRank.along,e.eq_of_nhds]

theorem inner_noThrough (v : TraceVacuum l j A B G F) :
    NoThrough (core v.R v.z) (closure (core v.R v.z)) v.F := by
  obtain ⟨Z,d,_,e⟩ := cut_regular (coreSet_compact v.dom) v.coreVac.isOpen (core_sub v.dom)
    (by norm_num : (1:ℕ∞ω) ≤ 2) v.coreVac.contDiffOn
  apply local_noThrough v.dom.ci v.dom.oi.measurableSet
  intro φ c k
  have tan : TangentTrace v.R v.z (φ • Z) := by
    intro y
    obtain ⟨r,h⟩ := v.tangent₁ y
    refine ⟨φ (torusMap v.R v.z y) • r,?_⟩
    change _ = φ _ • Z _
    rw [map_smul,h,(e _ (Or.inr (mem_range_self y))).eq_of_nhds,v.trace₁]
  refine (setIntegral_congr_fun v.dom.oi.measurableSet ?_).trans
    (Stress.core_div v.dom.inner v.dom.oi v.dom.ci (c.smul d) k.smul_right tan)
  intro x hx
  exact div_mul c d (e x (Or.inl (subset_closure hx))) ((inner_side v).div x hx)

theorem middle_noThrough (u : WallData v H μ p q b i o U V D W Ψ C) :
    NoThrough (core v.S v.w \ core v.R v.z) (closure (core v.S v.w \ core v.R v.z)) v.G := by
  obtain ⟨Z,d,_,e⟩ := cut_regular (shellSet_compact v.dom) v.shellVac.isOpen (shell_sub v.dom)
    (by norm_num : (1:ℕ∞ω) ≤ 2) v.shellVac.contDiffOn
  have s := middle_side u
  apply local_noThrough s.cp s.md
  intro φ c k
  have ti : TangentTrace v.R v.z (φ • Z) := by
    intro y
    obtain ⟨r,h⟩ := v.tangent₂ y
    refine ⟨φ (torusMap v.R v.z y) • r,?_⟩
    change _ = φ _ • Z _
    rw [map_smul,h,(e _ (Or.inl (Or.inr (mem_range_self y)))).eq_of_nhds,v.trace₂]
  have to' : TangentTrace v.S v.w (φ • Z) := by
    intro y
    obtain ⟨r,h⟩ := v.tangent₃ y
    refine ⟨φ (torusMap v.S v.w y) • r,?_⟩
    change _ = φ _ • Z _
    rw [map_smul,h,(e _ (Or.inr (mem_range_self y))).eq_of_nhds,v.trace₃]
  have eq : EqOn (fun x => fderiv ℝ φ x (v.G x)) (fieldDiv (φ • Z))
      (core v.S v.w \ core v.R v.z) := fun x hx => div_mul c d
    (e _ (Or.inl (Or.inl ⟨subset_closure hx.1,hx.2⟩))) (s.div _ hx)
  have int : IntegrableOn (fieldDiv (φ • Z)) (core v.S v.w) :=
    ((QSRank.continuous_fieldDiv (c.smul d)).continuousOn.integrableOn_compact
      v.dom.co).mono_set subset_closure
  rw [setIntegral_congr_fun s.md eq,setIntegral_sdiff v.dom.oi.measurableSet int v.dom.nested,
    Stress.core_div v.dom.outer v.dom.oo v.dom.co (c.smul d) k.smul_right to',
    Stress.core_div v.dom.inner v.dom.oi v.dom.ci (c.smul d) k.smul_right ti,sub_zero]

end MaterialPath

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
