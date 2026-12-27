/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelCapTransportTime
public import PlasmaLean.Design.CircularMovingGraphRelProductLimitLabWeight

/-! # Affine dependence of the relativistic streaming term on the fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Transport

open scoped RealInnerProductSpace

open Average (V V_smooth)

variable {m q : Fin 6 → ℝ} {φ : Weight}

def electric : Values →L[ℝ] Space :=
  readE.comp (ContinuousLinearMap.fst ℝ Fiber Space)

def magnetic : Values →L[ℝ] Space :=
  readB.comp (ContinuousLinearMap.fst ℝ Fiber Space) + ContinuousLinearMap.snd ℝ Fiber Space

def kick (m q : ℝ) (p : Space) : Values →L[ℝ] ℝ × Point :=
  ((ContinuousLinearMap.inr ℝ ℝ Point).comp (ContinuousLinearMap.inr ℝ Space Space)).comp
    (q • (electric + (crossBilinear (V m p)).comp magnetic))

def streaming (m q : Fin 6 → ℝ) (φ : Weight) (t : ℝ) : Probe := fun x u y =>
  fderiv ℝ (φ y.1) (t,x,y.2) ((1,V (m y.1) y.2,0) + kick (m y.1) (q y.1) y.2 u)

theorem kick_eq (m q : ℝ) (p : Space) (u : Values) :
    (1,V m p,0) + kick m q p u =
      (1,V m p,q • (readE u.1 + cross (V m p) (readB u.1 + u.2))) := by
  change (1+(0:ℝ),V m p + 0,0 + q • (readE u.1 + cross (V m p) (readB u.1 + u.2))) = _
  rw [add_zero,add_zero,zero_add]

theorem kick_cont {m : ℝ} (pm : 0 < m) (q : ℝ) : Continuous (kick m q) := by
  unfold kick
  have h := crossBilinear.continuous.comp (V_smooth pm).continuous
  exact continuous_const.clm_comp
    ((continuous_const.add (h.clm_comp continuous_const)).const_smul q)

theorem streaming_joint (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (d : ∀ i, ContDiff ℝ 1 (φ i)) (t : ℝ) :
    Continuous (fun z : Space × Values × Species.Momentum =>
      streaming m q φ t z.1 z.2.1 z.2.2) := by
  have c : Continuous (fun y : Species.Momentum => V (m y.1) y.2) :=
    continuous_prod_of_discrete_left.mpr fun i => (V_smooth (pm i)).continuous
  have k : Continuous (fun y : Species.Momentum => kick (m y.1) (q y.1) y.2) :=
    continuous_prod_of_discrete_left.mpr fun i => kick_cont (pm i) (q i)
  have l : Continuous (fun y : Fin 6 × ℝ × Point => fderiv ℝ (φ y.1) y.2) :=
    continuous_prod_of_discrete_left.mpr fun i => (d i).continuous_fderiv one_ne_zero
  have a := l.comp (show Continuous (fun z : Space × Values × Species.Momentum =>
    (z.2.2.1,t,z.1,z.2.2.2)) by fun_prop)
  have b : Continuous (fun z : Space × Values × Species.Momentum => z.2.2) := by fun_prop
  exact a.clm_apply ((continuous_const.prodMk
    ((c.comp b).prodMk continuous_const)).add
      ((k.comp b).clm_apply (continuous_fst.comp continuous_snd)))

theorem budget (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (d : ∀ i, ContDiff ℝ 1 (φ i)) (k : ∀ i, HasCompactSupport (φ i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i z,
      ‖fderiv ℝ (φ i) z‖ * ‖((1:ℝ),V (m i) z.2.2,(0:Space))‖ ≤ C ∧
      ‖fderiv ℝ (φ i) z‖ * ‖kick (m i) (q i) z.2.2‖ ≤ C := by
  let B (i : Fin 6) (z : ℝ × Point) := ‖fderiv ℝ (φ i) z‖ *
    max ‖((1:ℝ),V (m i) z.2.2,(0:Space))‖ ‖kick (m i) (q i) z.2.2‖
  have c (i) : Continuous (B i) := by
    have l : Continuous (fun z : ℝ × Point => z.2.2) := by fun_prop
    exact (d i).continuous_fderiv one_ne_zero |>.norm.mul
      ((continuous_const.prodMk ((((V_smooth (pm i)).continuous.comp l)).prodMk
        continuous_const)).norm.max (((kick_cont (pm i) (q i)).comp l).norm))
  have e (i) : HasCompactSupport (B i) := ((k i).fderiv ℝ).norm.mul_right
  choose A a using fun i => (e i).exists_bound_of_continuous (c i)
  obtain ⟨C,b⟩ := (Set.finite_range A).bddAbove
  refine ⟨max C 0,le_max_right _ _,fun i z => ?_⟩
  have p := (le_abs_self _).trans ((a i z).trans ((b (mem_range_self i)).trans (le_max_left _ 0)))
  exact ⟨(mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)).trans p,
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)).trans p⟩

theorem streaming_growth (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (d : ∀ i, ContDiff ℝ 1 (φ i)) (k : ∀ i, HasCompactSupport (φ i)) :
    ∃ C : ℝ, ∀ t, LinearGrowth (streaming m q φ t) C := by
  obtain ⟨C,p,e⟩ := budget pm q d k
  refine ⟨C,fun t => ⟨p,streaming_joint pm q d t,?_,?_⟩⟩
  · intro x u y
    obtain ⟨a,b⟩ := e y.1 (t,x,y.2)
    let f := fderiv ℝ (φ y.1) (t,x,y.2)
    let j := kick (m y.1) (q y.1) y.2
    rw [streaming,map_add,mul_add,mul_one]
    exact (norm_add_le _ _).trans (add_le_add ((f.le_opNorm _).trans a)
      (((f.comp j).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((f.opNorm_comp_le j).trans b) (norm_nonneg _))))
  · intro x u v y
    let f := fderiv ℝ (φ y.1) (t,x,y.2)
    let j := kick (m y.1) (q y.1) y.2
    rw [streaming,streaming,← map_sub,add_sub_add_left_eq_sub,← map_sub]
    exact ((f.comp j).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((f.opNorm_comp_le j).trans (e y.1 (t,x,y.2)).2) (norm_nonneg _))

end Transport

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
