/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularMass

/-! # Real L² bounds on phase representatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {F G : Phase → ℝ} {A B : ℝ}


def size (F : Phase → ℝ) := (eLpNorm F 2 ν).toReal

structure Bound (F : Phase → ℝ) (A : ℝ) : Prop where
  mem : MemLp F 2 ν
  le : size F ≤ A

theorem size_nonneg (F : Phase → ℝ) : 0 ≤ size F := ENNReal.toReal_nonneg

theorem size_eq (m : MemLp F 2 ν) : size F = ‖m.toLp F‖ := (Lp.norm_toLp F m).symm

theorem self_bound (m : MemLp F 2 ν) : Bound F (size F) := ⟨m,le_rfl⟩

theorem Bound.nonneg (f : Bound F A) : 0 ≤ A := (size_nonneg _).trans f.le

theorem Bound.integral (f : Bound F A) : (∫ z, F z ^ 2 ∂ν) ≤ A^2 :=
  (square_integral f.mem).symm.trans_le (pow_le_pow_left₀ (size_nonneg _) f.le 2)

theorem Bound.of_square (m : MemLp F 2 ν) (p : 0 ≤ A)
    (i : (∫ z, F z ^ 2 ∂ν) ≤ A^2) : Bound F A := by
  rw [← square_integral m] at i
  exact ⟨m,le_of_sq_le_sq i p⟩

theorem Bound.mono (f : Bound F A) (j : A ≤ B) : Bound F B := ⟨f.mem,f.le.trans j⟩

theorem Bound.of_eLpNorm (m : MemLp F 2 ν) (h : eLpNorm F 2 ν ≤ ENNReal.ofReal A)
    (p : 0 ≤ A) : Bound F A :=
  ⟨m,(ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal p)⟩

theorem Bound.eLp (f : Bound F A) : eLpNorm F 2 ν ≤ ENNReal.ofReal A :=
  (ENNReal.ofReal_toReal f.mem.eLpNorm_lt_top.ne).symm.trans_le (ENNReal.ofReal_le_ofReal f.le)

theorem Bound.congr (f : Bound F A) (h : F =ᵐ[ν] G) : Bound G A := by
  refine ⟨f.mem.ae_eq h,?_⟩
  rw [size,← eLpNorm_congr_ae h]
  exact f.le

theorem Bound.add (f : Bound F A) (g : Bound G B) : Bound (F+G) (A+B) := by
  have m := f.mem.add g.mem
  refine ⟨m,?_⟩
  rw [size_eq m,MemLp.toLp_add f.mem g.mem]
  refine (norm_add_le ..).trans ?_
  rw [Lp.norm_toLp,Lp.norm_toLp]
  exact add_le_add f.le g.le

theorem Bound.sub (f : Bound F A) (g : Bound G B) : Bound (F-G) (A+B) := by
  have m := f.mem.sub g.mem
  refine ⟨m,?_⟩
  rw [size_eq m,MemLp.toLp_sub f.mem g.mem]
  refine (norm_sub_le ..).trans ?_
  rw [Lp.norm_toLp,Lp.norm_toLp]
  exact add_le_add f.le g.le

theorem Bound.smul (f : Bound F A) (c : ℝ) : Bound (c • F) (|c| * A) := by
  have m := f.mem.const_smul c
  refine ⟨m,?_⟩
  rw [size_eq m,MemLp.toLp_const_smul c f.mem,norm_smul,Real.norm_eq_abs,Lp.norm_toLp]
  exact mul_le_mul_of_nonneg_left f.le (abs_nonneg _)

theorem Bound.neg (f : Bound F A) : Bound (-F) A := by
  simpa using f.smul (-1)

theorem Bound.swap (f : Bound (F-G) A) : Bound (G-F) A := by simpa using f.neg

theorem Bound.exists_of_continuous {ι : Type} {l : Filter ι} {G : ι → Phase → ℝ}
    (m : ∀ᶠ i in l, MemLp (G i) 2 ν)
    (c : Tendsto (fun i => eLpNorm (G i) 2 ν) l (𝓝 0)) {b : ℝ} (p : 0 < b) :
    ∀ᶠ i in l, Bound (G i) b := by
  filter_upwards [m,c.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr p))] with i mi hi
  exact Bound.of_eLpNorm mi hi.le p.le

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
