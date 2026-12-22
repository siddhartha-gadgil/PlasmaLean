/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSample
public import PlasmaLean.Design.CircularMovingTubeHolDeriv

/-! # Uniform control of the pressure functions off the central graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric JetData
open scoped Interval

namespace MetricSheet

open Setup

variable {t m M β N μ r C : ℝ} (S : MetricSheet t m M β)

def sample (v : Angles) (p j : ℂ) : Sample := (S.packet v,S.Q v,p,j)

theorem outputs (z w : Angles) (j : ℂ) :
    Sample.outputs (S.sample (w.1,z.2) w.2 j) =
    (S.H z w,S.V z w,S.bend z w / j^2) := rfl

def SampleAt (N μ : ℝ) (v : Angles) :=
  S.sample v 0 1 ∈ Sample.base N μ ∧
  DifferentiableAt ℂ S.f.a v ∧ DifferentiableAt ℂ S.f.b v ∧
  DifferentiableAt ℂ S.f.c v ∧ DifferentiableAt ℂ S.f.e v ∧
  DifferentiableAt ℂ S.P v ∧ DifferentiableAt ℂ S.Q v

structure SampleBounds (N μ r C : ℝ) : Prop where
  pr : 0 < r
  pc : 0 < C
  bound : ∀ p ∈ cthickening r (Sample.base N μ), Sample.valid p ∧ ‖Sample.outputs p‖ ≤ C
  lip : ∀ p ∈ cthickening r (Sample.base N μ), ∀ q ∈ cthickening r (Sample.base N μ),
    ‖Sample.outputs p-Sample.outputs q‖ ≤ C*‖p-q‖

theorem sample_bounds (N : ℝ) (pm : 0 < μ) : ∃ r C : ℝ, SampleBounds N μ r C := by
  obtain ⟨r,C,pr,pc,h,l⟩ := Sample.neighborhood (N := N) pm
  exact ⟨r,C,pr,pc,h,l⟩

variable {S T : MetricSheet t m M β} {z w v : Angles} {p j : ℂ}

theorem sample_dist (S : MetricSheet t m M β) (v : Angles) (p j : ℂ) :
    ‖S.sample v p j - S.sample v 0 1‖ = max ‖p‖ ‖j-1‖ := by
  simp [sample,Prod.norm_def]

theorem SampleAt.mem (h : S.SampleAt N μ v) (hp : ‖p‖ ≤ r) (hj : ‖j-1‖ ≤ r) :
    S.sample v p j ∈ cthickening r (Sample.base N μ) := by
  refine mem_cthickening_of_dist_le _ _ _ _ h.1 ?_
  rw [dist_eq_norm,sample_dist]
  exact max_le hp hj

theorem SampleBounds.control (b : SampleBounds N μ r C)
    (h : S.SampleAt N μ (w.1,z.2)) (hp : ‖w.2‖ ≤ r) (hj : ‖j-1‖ ≤ r) :
    S.HolAt z w ∧ ‖S.H z w‖ ≤ C ∧ ‖S.V z w‖ ≤ C ∧ ‖S.bend z w / j^2‖ ≤ C := by
  obtain ⟨⟨good,nz,_⟩,bd⟩ := b.bound _ (h.mem hp hj)
  rw [S.outputs,Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff] at bd
  obtain ⟨_,a,c,d,e,f,g⟩ := h
  exact ⟨⟨⟨a,c,d,e,nz,good⟩,f,g⟩,bd⟩

theorem SampleBounds.compare (b : SampleBounds N μ r C)
    (h : S.SampleAt N μ (w.1,z.2)) (k : T.SampleAt N μ (w.1,z.2))
    (hp : ‖w.2‖ ≤ r) (hj : ‖j-1‖ ≤ r) {a : ℝ}
    (d : ‖T.sample (w.1,z.2) 0 1 - S.sample (w.1,z.2) 0 1‖ ≤ a) :
    ‖T.H z w-S.H z w‖ ≤ C*a ∧ ‖T.V z w-S.V z w‖ ≤ C*a ∧
      ‖T.bend z w / j^2 - S.bend z w / j^2‖ ≤ C*a := by
  have le : ‖T.sample (w.1,z.2) w.2 j - S.sample (w.1,z.2) w.2 j‖ ≤ a := by
    simpa [sample,Prod.norm_def] using d
  have e := (b.lip _ (k.mem hp hj) _ (h.mem hp hj)).trans (mul_le_mul_of_nonneg_left le b.pc.le)
  rwa [T.outputs,S.outputs,Prod.mk_sub_mk,Prod.mk_sub_mk,Prod.norm_def,
    Prod.norm_def,max_le_iff,max_le_iff] at e

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
