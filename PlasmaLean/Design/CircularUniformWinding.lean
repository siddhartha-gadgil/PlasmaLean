/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularUniformDeviation
public import PlasmaLean.Design.CircularUniformCollar
public import PlasmaLean.Design.CircularCurrentConstruction

/-! # Uniform vacuum approximation from bounded normalized trace data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Cauchy
open Metric
variable {ι : Type*} {B : Space → Space} {ω : ℝ} {t x r b : ι → ℝ}

theorem uniform_winding {R z : ℝ → ℝ → ℝ} {U : Set Space}
    (emb : EmbeddedTorus R z) (vac : VacuumField U B) (sub : range (torusMap R z) ⊆ U)
    (seed : ImmersedSeed (torusMap R z) (B ∘ torusMap R z) ω)
    (a : ∀ i, WindingTrace (torusMap R z) (B ∘ torusMap R z) (t i) (x i) (r i) (b i))
    (s : ι → ℝ) (nz : ∀ i, s i ≠ 0)
    (hd : ∀ y, UniformData (deviation (torusMap R z) B (fun i => (a i).X) s) y) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∃ V : ι → Space → Space,
      (∀ i, VacuumField (thickening δ (range (torusMap R z))) (V i)) ∧
      (∀ y i, V i (torusMap R z y) = (a i).X y) ∧
      ∀ p ∈ thickening δ (range (torusMap R z)), ∀ i, ‖V i p - B p‖ ≤ |s i| * D ∧
        ‖fderiv ℝ (V i) p - fderiv ℝ B p‖ ≤ |s i| * D := by
  let K := torusMap R z
  have base : AnalyticOnNhd ℝ (B ∘ K) univ := fun y _ =>
    (vac.analyticOnNhd _ (sub (mem_range_self y))).comp (seed.ak y trivial)
  let Y := deviation K B (fun i => (a i).X) s
  have xa (i u v) : Y i (u+2*π,v) = Y i (u,v) := by
    simp only [Y,deviation,Pi.smul_apply,Pi.sub_apply,Function.comp_apply,(a i).xa,K,seed.kx]
  have xu (i u v) : Y i (u,v+2*π) = Y i (u,v) := by
    simp only [Y,deviation,Pi.smul_apply,Pi.sub_apply,Function.comp_apply,(a i).xu,K,seed.ku]
  obtain ⟨δ,D,pδ,pD,W,vw,bd,val⟩ := uniform_torus_collar emb emb.injective xa xu
    (fun y => uniform_deviation seed base a s y (hd y))
  obtain ⟨ε,pe,inc⟩ := emb.periodicTorus.isCompact_range_torusMap.exists_thickening_subset_open
    vac.isOpen sub
  refine ⟨min ε δ,D,lt_min pe pδ,pD,fun i => B - (-s i) • W i,?_,?_,?_⟩
  · intro i
    exact (vac.mono isOpen_thickening ((thickening_mono (min_le_left _ _) _).trans inc)).sub
      (((vw i).mono isOpen_thickening (thickening_mono (min_le_right _ _) _)).smul _)
  · intro y i
    simp only [Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,val,Y,deviation,Function.comp_apply,neg_smul,
      smul_inv_smul₀ (nz i),sub_neg_eq_add,K]
    abel
  · intro p hp i
    have hw := thickening_mono (min_le_right ε δ) _ hp
    have hb := inc (thickening_mono (min_le_left ε δ) _ hp)
    obtain ⟨bo,db⟩ := bd p hw i
    have d := ((vw i).contDiffOn.contDiffAt ((vw i).isOpen.mem_nhds hw)).differentiableAt
      (by norm_num)
    have dv := (vac.contDiffOn.contDiffAt (vac.isOpen.mem_nhds hb)).differentiableAt
      (by norm_num)
    constructor
    · simp only [Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,neg_smul,sub_neg_eq_add,add_sub_cancel_left,
        norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left bo (abs_nonneg _)
    · rw [fderiv_sub dv (d.const_smul (-s i)),fderiv_const_smul d,neg_smul,sub_neg_eq_add,
        add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left db (abs_nonneg _)

end Cauchy

end PlasmaLean.Circular.Construction.Flow
