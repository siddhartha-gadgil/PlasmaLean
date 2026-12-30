/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltMajor

/-! # Uniform first derivatives on every subluminal velocity range -/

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
variable {y : ℕ → ℝ → ℝ → ℝ} {r : ℝ}

/-- Bound a speed expansion, with either the value weights or their
first speed derivatives. The estimate is independent of the truncation. -/
theorem Chain.sum_decay (c : Chain y) (p : r ∈ Ico (0:ℝ) 1) (j k : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (n : ℕ), ∀ v ∈ Icc (0:ℝ) r, ∀ t ≥ (0:ℝ), ∀ z ∈ Icc (-1:ℝ) 1,
      |partialSum y j k n v t z| ≤ C * exp (-t) ∧
      |radialSum y j k n v t z| ≤ C * exp (-t) := by
  obtain ⟨a,b,d⟩ := exists_between p.2
  obtain ⟨R,l,m⟩ := exists_between d
  have pa := p.1.trans_lt b
  have q := pa.trans l
  obtain ⟨D,g,h⟩ := c.decay (r:=R) ⟨q,m⟩ j k
  have s := major_summable pa l
  have pos (i) : 0 ≤ major a R i := by unfold major; positivity
  refine ⟨(∑' i, major a R i)*D,mul_nonneg (tsum_nonneg pos) g,?_⟩
  intro n v hv t ht z hz
  rw [mul_assoc]
  have u : v ∈ Icc (0:ℝ) a := ⟨hv.1,hv.2.trans b.le⟩
  have aux (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ major a R i * R^i) :
      |∑ i ∈ Finset.range (n+1), f i * jet y j k i t z| ≤
        (∑' i, major a R i) * (D*exp (-t)) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (s.sum_le_tsum (Finset.range (n+1)) (fun i _ => pos i)) (by positivity))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_right (hf i) (abs_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h i t ht z hz) (pos i)
  exact ⟨aux (fun i => v^i) (fun i => (major_estimate pa l u i).1),
    aux (fun i => (i:ℝ)*v^(i-1)) (fun i => (major_estimate pa l u i).2)⟩

def speedDecay (f : Response) (r C : ℝ) : Prop :=
  ∀ v ∈ Icc (0:ℝ) r, ∀ t ≥ (0:ℝ), ∀ z ∈ Icc (-1:ℝ) 1,
    let D := C * exp (-t)
    |f v t z| ≤ D ∧ |deriv (fun u => f u t z) v| ≤ D ∧
    |deriv (fun s => f v s z) t| ≤ D ∧ |deriv (f v t) z| ≤ D

theorem Chain.speed_decay (c : Chain y) (p : r ∈ Ico (0:ℝ) 1) :
    ∃ C ≥ (0:ℝ), ∀ n : ℕ, speedDecay (partialSum y 1 0 n) r C := by
  obtain ⟨A,a,g⟩ := c.sum_decay p 1 0
  obtain ⟨B,b,h⟩ := c.sum_decay p 2 0
  obtain ⟨C,d,l⟩ := c.sum_decay p 1 1
  refine ⟨A+B+C,by positivity,?_⟩
  intro n v u t ht z hz D
  rw [(partial_v _ _ _ _ _ _ _).deriv,(c.partial_time _ _ _ _ _ _).deriv,
    (c.partial_z _ _ _ _ _ _).deriv]
  have i : A*exp (-t) ≤ D :=
    mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
  exact ⟨(g n v u t ht z hz).1.trans i,(g n v u t ht z hz).2.trans i,
    (h n v u t ht z hz).1.trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le),
    (l n v u t ht z hz).1.trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)⟩

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
