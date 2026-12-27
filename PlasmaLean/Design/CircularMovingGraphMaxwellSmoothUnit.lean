/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothPointwise
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Normalized kernels and the action of translation on Maxwell states -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff

namespace Kernel


open Metric
open scoped ENNReal

/-- The spatial regularizers in the approximation, with physical mass one. -/
structure UnitAt (k : Kernel) (h : ℝ) : Prop where
  pos : ∀ x, 0 ≤ k.f x
  mass : ∫ x, k.f x = 1
  radius : ∀ x, h ≤ ‖x‖ → k.f x = 0

def bump {h : ℝ} (p : 0 < h) : ContDiffBump (0 : Space) :=
  ⟨h/2,h,half_pos p,half_lt_self p⟩

def regularizer {h : ℝ} (p : 0 < h) : Kernel where
  f := (bump p).normed volume
  smooth := (bump p).contDiff_normed
  compact := (bump p).hasCompactSupport_normed
  even := (bump p).normed_neg

theorem regularizer_unit {h : ℝ} (p : 0 < h) : (regularizer p).UnitAt h := by
  refine ⟨(bump p).nonneg_normed,(bump p).integral_normed,?_⟩
  intro x a
  by_contra d
  have b : x ∈ Function.support ((bump p).normed volume) := d
  rw [ContDiffBump.support_normed_eq,mem_ball_zero_iff] at b
  exact a.not_gt b

variable {k : Kernel} {h : ℝ}

theorem UnitAt.l1 (p : k.UnitAt h) : ∫ x, ‖k.f x‖ = 1 := by
  simp_rw [fun x => Real.norm_of_nonneg (p.pos x)]
  exact p.mass

def moved (x : Space) (U : State) : State :=
  Lp.compMeasurePreserving _ (measurePreserving_sub_right volume x) U

theorem moved_cont : Continuous (fun z : Space × State => moved z.1 z.2) := by
  let g := fun z : Space × State =>
    (⟨fun y => y-z.1,continuous_id.sub continuous_const⟩ : C(Space,Space))
  have cg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
    (show Continuous (fun w : (Space × State) × Space => w.2-w.1.1) by fun_prop)
  exact continuous_snd.compMeasurePreservingLp cg
    (fun z => measurePreserving_sub_right volume z.1) (by norm_num)

theorem moved_ae (x : Space) (U : State) : ∀ᵐ y, moved x U y = U (y-x) :=
  Lp.coeFn_compMeasurePreserving U (measurePreserving_sub_right volume x)

theorem moved_zero (U : State) : moved 0 U = U := by
  apply Lp.ext
  filter_upwards [moved_ae 0 U] with y a
  rw [a,sub_zero]

theorem moved_norm (x : Space) (U : State) : ‖moved x U‖ = ‖U‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_sub_right volume x)).norm_map U

variable (k : Kernel)

def blend (U : State) := ∫ x, k.f x • moved x U

theorem blend_int (U : State) : Integrable (fun x => k.f x • moved x U) := by
  exact (k.smooth.continuous.smul
    (moved_cont.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
      k.compact.smul_right

theorem blend_le (U : State) (p : k.UnitAt h) : ‖k.blend U‖ ≤ ‖U‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [norm_smul,moved_norm,integral_mul_const,p.l1,one_mul]

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
