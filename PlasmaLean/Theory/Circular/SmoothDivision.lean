/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Smooth division in one real coordinate by averaging a derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular
open Set Filter Topology MeasureTheory
open scoped ENat

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The divided difference across the first-coordinate hyperplane, extended
to that hyperplane by the corresponding partial derivative. -/
def divideFirst (f : ℝ × E → F) (p : ℝ × E) :=
  ∫ t in (0:ℝ)..1, fderiv ℝ f (t*p.1,p.2) (1,0)

private theorem segment {f : ℝ × E → F} {z : E} {n : ℕ}
    (h : ContDiffAt ℝ n f (0,z)) :
    ∃ u : Set (ℝ × E), IsOpen u ∧ ((0:ℝ),z) ∈ u ∧
      ∀ p ∈ u, ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ n f (t*p.1,p.2) := by
  let L := fun w : (ℝ × E) × ℝ => (w.2*w.1.1,w.1.2)
  have c : Continuous L := by unfold L; fun_prop
  let s := {w | ContDiffAt ℝ n f (L w)}
  have sub : {((0:ℝ),z)} ×ˢ Icc (0:ℝ) 1 ⊆ interior s := by
    rintro ⟨p,t⟩ ⟨hp,_⟩
    change p = (0,z) at hp
    subst p
    apply mem_interior_iff_mem_nhds.mpr
    have hh : ContDiffAt ℝ n f (L ((0,z),t)) := by simpa [L] using h
    exact (c.tendsto _).eventually (hh.eventually (by simp))
  obtain ⟨u,v,hu,_,h₁,h₂,h₃⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    isOpen_interior sub
  exact ⟨u,hu,h₁ (mem_singleton _),fun p hp t ht =>
    interior_subset (h₃ (show (p,t) ∈ u ×ˢ v from ⟨hp,h₂ ht⟩))⟩

/-- Smooth division of a difference vanishing on the hyperplane. The
neighborhood controlling smoothness may depend on the requested order. -/
theorem divide_first [CompleteSpace F] {f : ℝ × E → F} {z : E}
    (h : ∀ n : ℕ, ContDiffAt ℝ n f (0,z)) :
    (∀ n : ℕ, ContDiffAt ℝ n (divideFirst f) (0,z)) ∧
    ∀ᶠ p in 𝓝 ((0:ℝ),z), f p - f (0,p.2) = p.1 • divideFirst f p := by
  constructor
  · intro n
    obtain ⟨u,hu,hz,reg⟩ := segment (h (n+1))
    let g := fun (p : ℝ × E) (t : ℝ) => fderiv ℝ f (t*p.1,p.2) (1,0)
    have cg : ContDiffOn ℝ n (Function.uncurry g) (u ×ˢ Icc (0:ℝ) 1) := by
      rintro ⟨p,t⟩ ⟨hp,ht⟩
      have df : ContDiffAt ℝ n (fderiv ℝ f) (t*p.1,p.2) :=
        (reg p hp t ht).fderiv_right (by simp)
      have c : ContDiffAt ℝ n (fun w : (ℝ × E) × ℝ => (w.2*w.1.1,w.1.2)) (p,t) := by fun_prop
      exact ((df.comp (p,t) c).clm_apply (contDiffAt_const (c := ((1:ℝ),(0:E))))).contDiffWithinAt
    have hi := ContDiffOn.parametric_integral (μ := volume) (f := g) (𝕜 := ℝ)
      (n := (n : ℕ∞)) hu isCompact_Icc Ioc_subset_Icc_self cg measure_Ioc_lt_top.ne
    have eq : divideFirst f = fun p => ∫ t in Ioc (0:ℝ) 1, g p t := by
      funext p
      exact intervalIntegral.integral_of_le zero_le_one
    rw [eq]
    simpa using hi.contDiffAt (hu.mem_nhds hz)
  · obtain ⟨u,hu,hz,reg⟩ := segment (h 1)
    filter_upwards [hu.mem_nhds hz] with p hp
    let L := fun t : ℝ => (t*p.1,p.2)
    have c : Continuous L := by unfold L; fun_prop
    have cd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : ContDiffAt ℝ 1 f (L t) := by
      rw [uIcc_of_le zero_le_one] at ht
      simpa only [Nat.cast_one] using reg p hp t ht
    let g := fun t => p.1 • fderiv ℝ f (L t) (1,0)
    have d (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt (f ∘ L) (g t) t := by
      have dl : HasDerivAt L (p.1 • ((1:ℝ),(0:E))) t := by
        simpa [L] using ((hasDerivAt_id' t).mul_const p.1).prodMk (hasDerivAt_const t p.2)
      simpa only [map_smul,g] using
        ((cd t ht).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t dl
    have cg : ContinuousOn g (uIcc (0:ℝ) 1) := by
      intro t ht
      have a := ((cd t ht).continuousAt_fderiv one_ne_zero).comp (f := L) (x := t) c.continuousAt
      exact (continuousAt_const.smul (a.clm_apply continuousAt_const)).continuousWithinAt
    simpa only [divideFirst,g,L,intervalIntegral.integral_smul,Function.comp_apply,
      one_mul,zero_mul,Prod.mk.eta] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt d cg.intervalIntegrable).symm

end PlasmaLean.Circular
