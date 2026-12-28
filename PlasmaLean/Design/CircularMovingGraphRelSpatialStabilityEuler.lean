/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityEscape

/-! # Exact invariance by tangential Euler steps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

namespace Invariance


variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {u : ℝ → X}
    {F : ℝ → X → X} {D : ℝ → Set X} {K h t ε : ℝ}

/-- A uniform first-order remainder. The approximating vector
field may be different off the invariant region. -/
def Expansion (u : ℝ → X) (F : ℝ → X → X) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ t ∈ Ico (0:ℝ) 10, ∀ h ∈ Ioc (0:ℝ) δ,
      ‖u (t+h) - (u t + h • F t (u t))‖ ≤ ε*h

private theorem grow (k : 0 ≤ K) (t₀ : 0 ≤ t) (h₀ : 0 ≤ h)
    (e : 0 ≤ ε) :
    ε*h+(K*h+1)*(ε*t*Real.exp (K*t)) ≤ ε*(t+h)*Real.exp (K*(t+h)) := by
  have a := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (K*h))
    (show 0 ≤ ε*t*Real.exp (K*t) by positivity)
  have b := mul_le_mul_of_nonneg_left (Real.one_le_exp (show 0 ≤ K*(t+h) by positivity))
    (mul_nonneg e h₀)
  rw [mul_add K,Real.exp_add] at b ⊢
  linarith only [a,b]

private theorem step {v : X} (k : 0 ≤ K) (t₀ : 0 ≤ t) (h₀ : 0 ≤ h)
    (e : 0 ≤ ε)
    (a : ‖u (t+h) - (u t + h • F t (u t))‖ ≤ ε*h)
    (l : ‖F t (u t)-F t v‖ ≤ K*‖u t-v‖)
    (d : ‖u t-v‖ ≤ ε*t*Real.exp (K*t)) :
    ‖u (t+h) - (v + h • F t v)‖ ≤ ε*(t+h)*Real.exp (K*(t+h)) := by
  have b : ‖u t + h • F t (u t) - (v + h • F t v)‖ ≤
      (K*h+1)*‖u t-v‖ := by
    rw [add_sub_add_comm,← smul_sub]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,Real.norm_of_nonneg h₀]
    linarith only [mul_le_mul_of_nonneg_left l h₀]
  apply le_trans _ (grow k t₀ h₀ e)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add a (b.trans (mul_le_mul_of_nonneg_left d (by positivity))))

/-- Tangency of a forward Euler step at each allowed point suffices
for the exact curve. There is no numerical convergence assumption. -/
theorem invariant (a : Expansion u F) (k : 0 ≤ K)
    (l : ∀ t v, ‖F t (u t)-F t v‖ ≤ K*‖u t-v‖)
    (init : u 0 ∈ D 0) (closed : ∀ t, IsClosed (D t)) {r : ℝ} (p : 0 < r)
    (next : ∀ t ∈ Icc (0:ℝ) 10, ∀ v ∈ D t, ∀ h ∈ Ioc (0:ℝ) r, v + h • F t v ∈ D (t+h))
    (ht : t ∈ Icc (0:ℝ) 10) : u t ∈ D t := by
  rcases ht.1.eq_or_lt with h|q
  · rwa [← h]
  rw [← (closed t).closure_eq,Metric.mem_closure_iff]
  intro η g
  let ε := η/2/(t*Real.exp (K*t))
  have e : 0 < ε := by unfold ε; positivity
  obtain ⟨δ,d,w⟩ := a ε e
  obtain ⟨n,i⟩ := exists_nat_gt (t/min δ r)
  have pn : 0 < (n:ℝ) := (by positivity : 0 < t/min δ r).trans i
  let h := t/n
  have ph : 0 < h := div_pos q pn
  have b : h ≤ min δ r := by
    rw [div_lt_iff₀ (lt_min d p),mul_comm] at i
    exact (div_le_iff₀ pn).mpr i.le
  have eq : n*h = t := mul_div_cancel₀ _ pn.ne'
  have aux (j : ℕ) (hj : j ≤ n) :
      ∃ v ∈ D (j*h), ‖u (j*h)-v‖ ≤ ε*(j*h)*Real.exp (K*(j*h)) := by
    induction j with
    | zero => simpa using (show ∃ v ∈ D 0, ‖u 0-v‖ ≤ 0 from ⟨_,init,by simp⟩)
    | succ j ih =>
      obtain ⟨v,hv,x⟩ := ih (Nat.le_of_succ_le hj)
      have lt : (j:ℝ)*h < t := (mul_lt_mul_of_pos_right
        (Nat.cast_lt.mpr (Nat.lt_of_succ_le hj)) ph).trans_eq eq
      have f : (j:ℝ)*h ∈ Ico (0:ℝ) 10 := ⟨by positivity,lt.trans_le ht.2⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      exact ⟨_,next _ (Ico_subset_Icc_self f) v hv _ ⟨ph,(le_min_iff.mp b).2⟩,
        step k f.1 ph.le e.le (w _ f _ ⟨ph,(le_min_iff.mp b).1⟩) (l _ _) x⟩
  obtain ⟨v,hv,z⟩ := aux n le_rfl
  rw [eq] at hv z
  refine ⟨v,hv,?_⟩
  rw [dist_eq_norm]
  apply z.trans_lt
  unfold ε
  rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact half_lt_self g

end Invariance

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
