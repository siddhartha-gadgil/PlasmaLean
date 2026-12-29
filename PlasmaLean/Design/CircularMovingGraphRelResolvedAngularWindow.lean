/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularAnnulusBound

/-! # A compact spacetime representative of the shifted angular orbit -/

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

variable {F G : Phase → ℝ} {s ε e : ℝ} {X : ℝ → Phase → ℝ}


def window (ε t : ℝ) :=
  Real.smoothTransition ((t+ε/2)/(ε/2)) * Real.smoothTransition (2-t)

theorem window_one (p : 0 < ε) (a : s ∈ Icc (0:ℝ) 1) : window ε s = 1 := by
  have v : 1 ≤ (s+ε/2)/(ε/2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [a.1]
  rw [window,Real.smoothTransition.one_of_one_le v,
    Real.smoothTransition.one_of_one_le (by linarith [a.2] : 1 ≤ 2-s),one_mul]

theorem window_low (p : 0 < ε) (h : s ≤ -(ε/2)) : window ε s = 0 := by
  rw [window,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)),zero_mul]

theorem window_high (h : 2 ≤ s) (ε : ℝ) : window ε s = 0 := by
  rw [window,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),mul_zero]

theorem window_smooth (ε : ℝ) : ContDiff ℝ 1 (window ε) :=
  (Real.smoothTransition.contDiff.comp <|
    (contDiff_id.add contDiff_const).div_const (ε/2)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

def testShift (X : ℝ → Phase → ℝ) (F : Phase → ℝ) (ε : ℝ) : Weight :=
  fun i y => window ε y.1 *
    (slot (X (y.1+ε)) i y.2 + y.1 * slot F i y.2)

theorem shift_eval (X : ℝ → Phase → ℝ) (F : Phase → ℝ)
    (p : 0 < ε) (a : s ∈ Icc (0:ℝ) 1) :
    eval (testShift X F ε) s = X (s+ε) + s • F := by
  funext z
  simp [eval,testShift,window_one p a,slot]

theorem shift_smooth (f : TestProfile F) (p : 0 < ε)
    (c : ∀ s > (0:ℝ), ∀ i, ∀ y : Point,
      ContDiffAt ℝ 1 (fun z : ℝ × Point => slot (X z.1) i z.2) (s,y)) (i : Fin 6) :
    ContDiff ℝ 1 (testShift X F ε i) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases h : 0 < y.1+ε
  · have d := (c _ h i y.2).comp y (show ContDiffAt ℝ 1
        (fun z : ℝ × Point => (z.1+ε,z.2)) y by fun_prop)
    exact ((window_smooth ε).comp contDiff_fst).contDiffAt.mul
      (d.add (contDiffAt_fst.mul ((f.smooth i).comp contDiff_snd).contDiffAt))
  · have a : y.1 < -(ε/2) := by linarith
    refine contDiffAt_const.congr_of_eventuallyEq (f:=fun _ => (0:ℝ)) ?_
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds a)] with z hz
    rw [testShift,window_low p hz.le,zero_mul]

theorem shift_compact (f : TestProfile F) (p : 0 < ε) {K : Set Phase} (k : IsCompact K)
    (h : ∀ s, ∀ z ∉ K, X s z = 0) (i : Fin 6) :
    HasCompactSupport (testShift X F ε i) := by
  let W := (fun z : Phase => (z.1,z.2.2)) '' (K ∪ tsupport F)
  have d : IsCompact W := (k.union f.compact.isCompact).image
    (continuous_fst.prodMk continuous_snd.snd)
  refine HasCompactSupport.intro ((isCompact_Icc (a:=-(ε/2)) (b:=(2:ℝ))).prod d) ?_
  intro z hz
  by_cases a : z.1 ≤ -(ε/2)
  · rw [testShift,window_low p a,zero_mul]
  by_cases v : 2 ≤ z.1
  · rw [testShift,window_high v,zero_mul]
  have b : (z.2.1,i,z.2.2) ∉ K ∪ tsupport F :=
    fun m => hz ⟨⟨le_of_not_ge a,le_of_not_ge v⟩,_,m,rfl⟩
  simp [testShift,slot,h _ _ (fun s => b (Or.inl s)),
    image_eq_zero_of_notMem_tsupport (f:=F) (x:=(z.2.1,i,z.2.2)) (fun s => b (Or.inr s))]

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
