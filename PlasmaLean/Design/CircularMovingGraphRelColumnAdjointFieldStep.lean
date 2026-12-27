/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnAdjointField

/-! # Smoothing a single moving step within its prescribed strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel


def wave (σ : ℝ) (x : ℝ × ℝ) := x.2 + σ*x.1

def step (σ : ℝ) (x : ℝ × ℝ) := if wave σ x < 0 then (0:ℝ) else 1

def ramp (η σ : ℝ) (x : ℝ × ℝ) := smoothTransition (wave σ x / η)

variable {σ η v : ℝ}

theorem ramp_smooth (η σ : ℝ) : ContDiff ℝ ∞ (ramp η σ) :=
  (show ContDiff ℝ ∞ smoothTransition from smoothTransition.contDiff).comp
    (show ContDiff ℝ ∞ (fun x => wave σ x / η) by unfold wave; fun_prop)

theorem ramp_flat (j : σ = -1 ∨ σ = 1) (p : 0 < η) (x : ℝ × ℝ)
    (h : strip η x ≠ 1) : ramp η σ x = step σ x ∧
      deriv smoothTransition (wave σ x / η) = 0 := by
  have b : η < |wave σ x| := by
    by_contra! ht
    apply h
    rw [strip,ite_eq_left]
    rcases j with rfl|rfl
    · left; simpa [wave,sub_eq_add_neg] using ht
    right; simpa [wave] using ht
  unfold ramp step
  split
  · next a =>
      have t := div_neg_of_neg_of_pos a p
      exact ⟨smoothTransition.zero_of_nonpos t.le,MaxwellGroup.transition_flat (.inl t)⟩
  next a =>
    rw [abs_of_nonneg (le_of_not_gt a)] at b
    have t := (one_lt_div p).mpr b
    exact ⟨smoothTransition.one_of_one_le t.le,MaxwellGroup.transition_flat (.inr t)⟩

theorem ramp_deriv (η σ v : ℝ) (x : ℝ × ℝ) (J : Space) :
    fderiv ℝ (fun y => ramp η σ y • J) x (1,v) =
      (deriv smoothTransition (wave σ x / η) * ((v+σ)/η)) • J := by
  let z (t : ℝ) := x + t • ((1,v):ℝ × ℝ)
  have zp : z 0 = x := by simp [z]
  have dz : HasDerivAt z (1,v) 0 := by
    simpa [z] using (((hasDerivAt_id' (0:ℝ)).smul_const ((1,v):ℝ × ℝ)).const_add x)
  have d := (((ramp_smooth η σ).smul (contDiff_const (c := J))).differentiable
    (by simp) (z 0)).hasFDerivAt.comp_hasDerivAt 0 dz
  have da : HasDerivAt (fun t => (z t).1) 1 0 := dz.fst
  have db : HasDerivAt (fun t => (z t).2) v 0 := dz.snd
  have m := ((db.add (da.const_mul σ)).div_const η)
  have h : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have b := d.unique ((((h.differentiable (by simp) _).hasDerivAt.comp 0 m)).smul_const J)
  simp only [zp,Pi.add_apply,mul_one] at b
  exact b

theorem FrontApprox.single (j : σ = -1 ∨ σ = 1) (J : Space) :
    FrontApprox (fun x => step σ x • J) := by
  have c : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have k : HasCompactSupport (deriv smoothTransition) :=
    HasCompactSupport.intro (isCompact_Icc (a:=(0:ℝ)) (b:=1)) (by
      intro x h
      apply MaxwellGroup.transition_flat
      simp only [mem_Icc] at h
      grind)
  obtain ⟨C,hC⟩ := k.exists_bound_of_continuous (c.continuous_deriv (by simp))
  have n := (norm_nonneg _).trans (hC 0)
  refine ⟨(1+2*C)*‖J‖,by positivity,fun η p => ?_⟩
  refine ⟨fun y => ramp η σ y • J,(ramp_smooth η σ).smul (contDiff_const (c := J)),fun x => ?_⟩
  by_cases h : strip η x = 1
  · constructor
    · have d : |step σ x - ramp η σ x| ≤ 1 := by
        have u := smoothTransition.le_one (wave σ x / η)
        have l := smoothTransition.nonneg (wave σ x / η)
        unfold step ramp
        split <;> rw [abs_le] <;> constructor <;> linarith
      rw [← sub_smul,norm_smul,Real.norm_eq_abs,h]
      have r : 1 ≤ (1+2*C)*(η+1) := by nlinarith
      exact (mul_le_mul_of_nonneg_right (d.trans r) (norm_nonneg J)).trans_eq (by ring)
    intro v hv
    have m : |v+σ| ≤ 2 := (abs_add_le _ _).trans (by rcases j with rfl|rfl <;> simp <;> linarith)
    rw [ramp_deriv,norm_smul,Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos p,h]
    have u := hC (wave σ x / η)
    rw [Real.norm_eq_abs] at u
    refine (mul_le_mul_of_nonneg_right (mul_le_mul u
      (div_le_div_of_nonneg_right m p.le) (by positivity) n) (norm_nonneg _)).trans ?_
    field_simp
    nlinarith [show 0 ≤ (1+2*C)*‖J‖*η by positivity,norm_nonneg J]
  have m := ramp_flat j p x h
  have b := strip_nonneg η x
  simp only [m.1,sub_self,norm_zero,ramp_deriv,m.2,zero_mul,zero_smul]
  exact ⟨by positivity,fun _ _ => by positivity⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
