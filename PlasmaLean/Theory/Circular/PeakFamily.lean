/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.CriticalBranch
public import PlasmaLean.Theory.Circular.UniformConcavity
public import PlasmaLean.Theory.Circular.SegmentTaylor
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Module

/-! # A uniform quadratic action barrier along a branch of critical points -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular
open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ} {J : ℝ × E → ℝ}

structure PeakFamily (J : ℝ × E → ℝ) (a : ℝ) (c : ℝ → E) (m : ℝ) : Prop where
  center : c a = 0
  regular : ∀ n : ℕ, ContDiffAt ℝ n c a
  positive : 0 < m
  critical : ∀ᶠ b in 𝓝 a, fderiv ℝ (fun x => J (b,x)) (c b) = 0
  barrier : ∀ᶠ z in 𝓝 (a,(0:E)), m*‖z.2-c z.1‖^2 ≤ J (z.1,c z.1)-J z

theorem peak_family [FiniteDimensional ℝ E] [CompleteSpace E]
    (cf : ∀ n : ℕ, ContDiffAt ℝ n J (a,0))
    (zero : fderiv ℝ (fun x => J (a,x)) 0 = 0)
    (neg : ∀ u : E, u ≠ 0 → fderiv ℝ (fderiv ℝ (fun x => J (a,x))) 0 u u < 0) :
    ∃ c m, PeakFamily J a c m := by
  obtain ⟨c,hc,sc,crit⟩ := critical_branch cf zero neg
  obtain ⟨m,hm,b⟩ := uniform_concavity cf neg
  refine ⟨c,m/2,hc,sc,by positivity,crit,?_⟩
  have reg : ∀ᶠ z in 𝓝 (a,(0:E)), ContDiffAt ℝ 2 J z :=
    (show ContDiffAt ℝ 2 J (a,0) by simpa using cf 2).eventually (by simp)
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (reg.and b)
  have small : ∀ᶠ z in 𝓝 (a,(0:E)), (z.1,c z.1) ∈ ball (a,(0:E)) r := by
    have s : ContinuousAt (fun z : ℝ × E => (z.1,c z.1)) (a,0) :=
      continuousAt_fst.prodMk_nhds ((sc 1).continuousAt.comp continuousAt_fst)
    exact s.eventually (by rw [show (fun z : ℝ × E => (z.1,c z.1)) (a,0) = (a,0) by simp [hc]]; exact ball_mem_nhds _ hr)
  filter_upwards [small,ball_mem_nhds (a,(0:E)) hr,(continuous_fst.tendsto (a,(0:E))).eventually crit]
    with z cz hz critz
  let u := z.2 - c z.1
  have line (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (z.1,c z.1+t • u) ∈ ball (a,(0:E)) r := by
    have w := (convex_ball (a,(0:E)) r) cz hz (sub_nonneg.mpr ht.2) ht.1
      (show 1-t+t=1 by ring)
    convert w using 1
    ext <;> simp [u,sub_smul,smul_sub]; module
  have along (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ContDiffAt ℝ 2 (fun x : E => J (z.1,x)) (c z.1+t • u) :=
    (h (line t ht)).1.comp _ (f := fun y : E => (z.1,y)) (by fun_prop)
  obtain ⟨t,ht,eq⟩ := segment_taylor along
  have top := (h (line t (Ioo_subset_Icc_self ht))).2 u
  rw [critz,zero_apply,sub_zero,show c z.1+u = z.2 from add_sub_cancel _ _] at eq
  change m/2*‖u‖^2 ≤ J (z.1,c z.1)-J (z.1,z.2)
  linarith

end PlasmaLean.Circular
