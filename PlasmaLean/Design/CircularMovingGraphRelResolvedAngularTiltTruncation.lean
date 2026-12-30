/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltBoundary

/-! # Uniform smallness of the meridian and initial residuals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

open Real

variable {y : ℕ → ℝ → ℝ → ℝ} {r R ε : ℝ}

theorem Chain.truncation (c : Chain y) (p : r ∈ Ioo (0:ℝ) 1)
    (a : 0 ≤ R) (j : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ n, ∀ v ∈ Icc (0:ℝ) R, ∀ t ≥ (0:ℝ), ∀ z ∈ Icc (-1:ℝ) 1,
      |(1-v*z)*partialSum y (j+1) 0 n v t z - meridian 0 (partialSum y j 0 n v t) z| ≤
        (R/r)^n * C := by
  obtain ⟨M,m,h⟩ := c.decay p (j+1) 0
  have pr := p.1
  refine ⟨R*M,by positivity,?_⟩
  intro n v hv t ht z hz
  have pv := hv.1
  rw [c.telescope,abs_neg,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg pv _)]
  apply le_trans (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (by positivity) (abs_le.mpr hz)).trans
      (pow_le_pow_left₀ pv hv.2 _)) (abs_nonneg _))
  have e := (h n t ht z hz).trans
    (mul_le_of_le_one_right m (exp_le_one_iff.mpr (neg_nonpos.mpr ht)))
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e a)
    (by positivity : 0 ≤ (R/r)^n))
  rw [div_pow,pow_succ]
  field_simp
  exact le_rfl

theorem Chain.residuals (c : Chain y) (a : R ∈ Ico (0:ℝ) 1) (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
    (∀ v ∈ Icc (0:ℝ) R, ∀ z ∈ Icc (-1:ℝ) 1,
      |(1-v*z)*partialSum y 1 0 n v 0 z - meridian 0 (quotient v) z| ≤ ε) ∧
    (∀ v ∈ Icc (0:ℝ) R, ∀ t ≥ (0:ℝ), ∀ z ∈ Icc (-1:ℝ) 1,
      |(1-v*z)*partialSum y 2 0 n v t z - meridian 0 (partialSum y 1 0 n v t) z| ≤ ε) := by
  obtain ⟨r,d,e⟩ := exists_between a.2
  have u : r ∈ Ioo (0:ℝ) 1 := ⟨a.1.trans_lt d,e⟩
  obtain ⟨A,_,g⟩ := c.truncation u a.1 0
  obtain ⟨B,b,j⟩ := c.quotient_error u d
  obtain ⟨D,_,l⟩ := c.truncation u a.1 1
  have x := div_nonneg a.1 u.1.le
  have y₀ := (div_lt_one u.1).mpr d
  have small (M : ℝ) : ∀ᶠ n : ℕ in atTop, (R/r)^n * M ≤ ε := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one x y₀).mul_const M
    rw [zero_mul] at h
    exact h.eventually (ge_mem_nhds p)

  filter_upwards [small (A+B),small D] with n m o
  refine ⟨?_,fun v hv t ht z hz => (l n v hv t ht z hz).trans o⟩
  intro v hv z hz
  apply (abs_sub_le _ (meridian 0 (partialSum y 0 0 n v 0) z) _).trans
  rw [abs_sub_comm (meridian 0 _ _)]
  rw [mul_add] at m
  exact (add_le_add (g n v hv 0 le_rfl z hz) ((j n v hv z hz).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one x y₀.le (Nat.le_succ n)) b))).trans m

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
