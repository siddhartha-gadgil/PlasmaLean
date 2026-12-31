/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRefitTerminal

/-! # The end of an optimized prefix with small upward excursions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved.Onset.Relaxation.Refit
open Set Filter Topology Metric

open Tritium

/-- Upward excursions of the measured quartic ratio are small in units
of its release value. No exact monotonicity is assumed. -/
def Excursion (Y : ℝ → ℝ) (M δ : ℝ) : Prop :=
  ∀ t ∈ Ioc (0:ℝ) 10, ∀ s ∈ Ioc (0:ℝ) t, Y t/t^4 ≤ Y s/s^4 + δ*M

variable {Y : ℝ → ℝ} {M η δ T : ℝ}

theorem Excursion.upper_control (x : Excursion Y M δ) (f : Record Y M)
    (p : T ∈ Ioc (0:ℝ) 10) :
    M ≤ upper Y T ∧ upper Y T ≤ (1+δ)*M := by
  have v := f.valid p
  refine ⟨le_of_tendsto f.release ?_,csSup_le v.inhabited ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT p.1] with s h
    exact le_csSup v.bound ⟨s,h,rfl⟩
  rintro _ ⟨s,h,rfl⟩
  rw [add_mul,one_mul]
  apply ge_of_tendsto (f.release.add_const (δ*M))
  filter_upwards [Ioc_mem_nhdsGT h.1] with u i
  exact x _ ⟨h.1,h.2.trans p.2⟩ _ i

theorem Excursion.lower_control (x : Excursion Y M δ) (f : Record Y M)
    (p : T ∈ Ioc (0:ℝ) 10) :
    Y T / T^4 - δ*M ≤ lower Y T := by
  apply le_csInf (f.valid p).inhabited
  rintro _ ⟨s,h,rfl⟩
  exact sub_le_iff_le_add.mpr (x _ p s h)

/-- At an interior horizon the best coefficient is close to M/(1+η)
and the signal is exactly at the lower allowed value, not at a rebound. -/
theorem Excursion.terminal (x : Excursion Y M δ) (f : Record Y M)
    (a : 0 < η) (b : η < 1) (u : δ < η) (j : horizon Y η < 10) :
    let T := horizon Y η
    let H := midpoint Y T
    M/(1+η) ≤ H ∧ H ≤ (1+δ)*M/(1+η) ∧ Y T = (1-η)*H*T^4 := by
  intro T H
  have p := f.first_pos a
  have i : 0 < 1+η := by positivity
  have y : (1+η)*H = upper Y T := by
    unfold H T
    rw [f.midpoint_eq a b j,mul_div_cancel₀ _ i.ne']
  obtain ⟨l,r⟩ := x.upper_control f p
  refine ⟨(div_le_iff₀' i).mpr (l.trans_eq y.symm),
    (le_div_iff₀' i).mpr (y.trans_le r),?_⟩
  have d : 0 < H := (f.valid p).mid
  have e : Y T / T^4 < (1+η)*H := by
    have v : Y T / T^4 - δ*M ≤ 2*H - upper Y T := by
      rw [show 2*H - upper Y T = lower Y T by unfold H midpoint; ring]
      exact x.lower_control f p
    have w : δ*M < 2*η*H := calc
      δ*M < η*M := mul_lt_mul_of_pos_right u f.positive
      _ ≤ η*((1+η)*H) := mul_le_mul_of_nonneg_left (l.trans_eq y.symm) a.le
      _ < 2*η*H := by linarith only [mul_lt_mul_of_pos_right b (mul_pos a d)]
    linarith only [y,v,w]
  have h : Fits Y H η T := (f.identified a b j).mpr rfl
  have g : |Y T / T^4 - H| = η*H := f.saturated a j h
  apply (div_eq_iff (pow_pos p.1 4).ne').mp
  rw [abs_eq (mul_nonneg a.le d.le)] at g
  rcases g with g|g <;> linarith only [g,e]

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved.Onset.Relaxation.Refit
