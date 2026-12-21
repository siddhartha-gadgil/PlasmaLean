/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.PhaseIntegral
public import PlasmaLean.Theory.Circular.SmoothDivision
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Smooth dependence of the phase integral on parameters -/

public section
namespace PlasmaLean.Circular
open Set Real MeasureTheory
open scoped ENat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}

theorem smooth_phase_average {f : E → ℝ → ℝ} {n : ℕ}
    (hf : ∀ t ∈ Icc 0 π, ContDiffAt ℝ n (Function.uncurry f) (z,t)) :
    ContDiffAt ℝ n (fun x => ∫ t in 0..π, f x t) z := by
  let s := {p | ContDiffAt ℝ n (Function.uncurry f) p}
  have sub : {z} ×ˢ Icc 0 π ⊆ interior s := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    change x = z at hx
    subst x
    exact mem_interior_iff_mem_nhds.mpr ((hf t ht).eventually (by simp))
  obtain ⟨u,v,hu,_,h₁,h₂,h₃⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    isOpen_interior sub
  have cf : ContDiffOn ℝ n (Function.uncurry f) (u ×ˢ Icc 0 π) := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    have h : (x,t) ∈ s := interior_subset (h₃ (show (x,t) ∈ u ×ˢ v from ⟨hx,h₂ ht⟩))
    exact ContDiffAt.contDiffWithinAt h
  have hi := ContDiffOn.parametric_integral (μ := volume) (f := f) (𝕜 := ℝ)
    (n := (n : ℕ∞)) hu isCompact_Icc Ioc_subset_Icc_self cf measure_Ioc_lt_top.ne
  simp_rw [intervalIntegral.integral_of_le pi_pos.le]
  simpa using hi.contDiffAt (hu.mem_nhds (h₁ (mem_singleton _)))

theorem phase_smooth {l r : E → ℝ} {w g : ℝ × E → ℝ} (hl : l z < r z)
    (cl : ∀ n : ℕ, ContDiffAt ℝ n l z) (cr : ∀ n : ℕ, ContDiffAt ℝ n r z)
    (cw : ∀ t ∈ Icc (l z) (r z), ∀ n : ℕ, ContDiffAt ℝ n w (t,z))
    (cg : ∀ t ∈ Icc (l z) (r z), ∀ n : ℕ, ContDiffAt ℝ n g (t,z))
    (pos : ∀ t ∈ Icc (l z) (r z), 0 < g (t,z)) (n : ℕ) :
    ContDiffAt ℝ n (fun x => ∫ u in 0..Real.pi, ((r x-l x)/2)^2 * Real.sin u ^2 *
      w ((l x+r x)/2-(r x-l x)/2*Real.cos u,x) *
      Real.sqrt (g ((l x+r x)/2-(r x-l x)/2*Real.cos u,x))) z := by
  apply smooth_phase_average
  intro t _
  let T := fun p : E × ℝ => ((l p.1+r p.1)/2-(r p.1-l p.1)/2*Real.cos p.2,p.1)
  have L : ContDiffAt ℝ n (fun p : E × ℝ => l p.1) (z,t) :=
    (cl n).comp (z,t) contDiffAt_fst
  have R : ContDiffAt ℝ n (fun p : E × ℝ => r p.1) (z,t) :=
    (cr n).comp (z,t) contDiffAt_fst
  have cT : ContDiffAt ℝ n T (z,t) := by unfold T; fun_prop
  have b : ContDiffAt ℝ n (fun p : E × ℝ => ((r p.1-l p.1)/2)^2 * Real.sin p.2^2) (z,t) :=
    by fun_prop
  have mem := phase_mem hl t
  have p : (g ∘ T) (z,t) ≠ 0 := (pos _ mem).ne'
  exact (b.mul ((cw _ mem n).comp (z,t) cT)).mul (((cg _ mem n).comp (z,t) cT).sqrt p)

end PlasmaLean.Circular
