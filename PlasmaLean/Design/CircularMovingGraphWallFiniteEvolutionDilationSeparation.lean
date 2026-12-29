/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDilationDynamics

/-! # Uniform temporal separation on an open ball of labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}

namespace Interior

variable {P : ℝ → Space ≃ₜ Space} {Ω : Set Space} {B : Space → Space} {a : ℝ} {I' : Set ℝ}

variable {x : Space}

/-- Strict differentiability in spacetime gives a two-time lower bound
on a common spatial neighborhood. The derivative is measured only at
the central point. -/
theorem separation_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : ℝ × Space → E} {w : E} {n : ℕ∞ω}
    (c : ContDiffAt ℝ n Z (0,x)) (hn : n ≠ 0)
    (d : HasDerivAt (fun t => Z (t,x)) w 0) (nz : w ≠ 0) :
    ∀ᶠ z : (ℝ × ℝ) × Space in 𝓝 ((0,0),x), z.1.1 ≠ z.1.2 →
      |z.1.1 - z.1.2| * (‖w‖/2) < ‖Z (z.1.1,z.2) - Z (z.1.2,z.2)‖ := by
  have f := (c.differentiableAt hn).hasFDerivAt
  have τ : HasDerivAt (fun t : ℝ => (t,x)) (1,0) 0 :=
    (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ _)
  have u : fderiv ℝ Z (0,x) (1,0) = w := (f.comp_hasDerivAt 0 τ).unique d
  have e := (c.hasStrictFDerivAt f hn).isLittleO.bound
    (div_pos (norm_pos_iff.mpr nz) (by norm_num : (0:ℝ) < 4))
  let pair := fun z : (ℝ × ℝ) × Space => ((z.1.1,z.2),(z.1.2,z.2))
  have cp : Continuous pair := by unfold pair; fun_prop
  filter_upwards [(cp.tendsto ((0,0),x)).eventually e] with z hz h
  obtain ⟨⟨t,s⟩,y⟩ := z
  change t ≠ s at h
  change |t-s| * (‖w‖/2) < ‖Z (t,y) - Z (s,y)‖
  change ‖Z (t,y) - Z (s,y) - fderiv ℝ Z (0,x) ((t,y)-(s,y))‖ ≤
    ‖w‖/4 * ‖(t,y)-(s,y)‖ at hz
  have step : (t,y)-(s,y) = (t-s) • ((1:ℝ),(0:Space)) := by
    ext <;> simp
  rw [step,map_smul,u,norm_smul,Prod.norm_mk,norm_one,norm_zero,max_eq_left zero_le_one,
    mul_one,Real.norm_eq_abs, norm_sub_rev] at hz
  have a := (norm_sub_norm_le _ _).trans hz
  rw [norm_smul,Real.norm_eq_abs] at a
  nlinarith [mul_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (norm_pos_iff.mpr nz)]

theorem separation_box {p : (ℝ × ℝ) × Space → Prop} {T : ℝ} (pt : 0 < T)
    (hx : x ∈ D) (op : IsOpen D) (e : ∀ᶠ z in 𝓝 ((0,0),x), p z) :
    ∃ τ ∈ Ioc 0 T, ∃ r > 0, ball x r ⊆ D ∧
      ∀ t ∈ Icc 0 τ, ∀ s ∈ Icc 0 τ, ∀ y ∈ ball x r, p ((t,s),y) := by
  rw [nhds_prod_eq,nhds_prod_eq] at e
  obtain ⟨L,hL,B,hB,w⟩ := mem_prod_iff.mp e
  obtain ⟨A,hA,C,hC,q⟩ := mem_prod_iff.mp hL
  obtain ⟨r,pr,g⟩ := Metric.mem_nhds_iff.mp (inter_mem hB (op.mem_nhds hx))
  obtain ⟨τ,pos,k⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (inter_mem (inter_mem hA hC) (ge_mem_nhds pt)))
  refine ⟨τ,⟨pos,(k (right_mem_Icc.mpr pos.le)).2⟩,r,pr,fun _ hy => (g hy).2,?_⟩
  intro t ht s hs y hy
  exact w ⟨q ⟨(k ht).1.1,(k hs).1.2⟩,(g hy).1⟩

end Interior

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
