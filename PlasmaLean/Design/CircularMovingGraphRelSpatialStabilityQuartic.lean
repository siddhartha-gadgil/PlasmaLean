/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySurveyed

/-! # A deterministic fourth-moment estimate for selecting a fraction of spatial cells -/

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

open Cuts GraphMetric.Dilation
open Bath.Burn.Retain
namespace Balancing


/-- A bias in the selection probability allows a small change of
volume at each step. This avoids losing a factor of two between
consecutive members of a nested family. -/
def score (R x : ℝ) := x^4 + 8*R*x^2 + 4*R^2

variable {R x y b p : ℝ}

theorem score_next (r : 0 ≤ R) (h : |y| ≤ b) :
    score R (x+y) ≤ score (R+b^2) x + (4*x^3+16*R*x)*y := by
  have e : y^2 ≤ b^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) h 2
  have a := mul_le_mul_of_nonneg_left e (sq_nonneg x)
  have d := mul_le_mul_of_nonneg_left e r
  have t := pow_le_pow_left₀ (sq_nonneg y) e 2
  unfold score
  linarith only [a,d,t,sq_nonneg (x*y-y^2),sq_nonneg (b^2)]

theorem score_step (r : 0 ≤ R) (h : |y| ≤ b) (q : p ∈ Icc (0:ℝ) 1) :
    p*score R (x+(1-p)*y) + (1-p)*score R (x-p*y) ≤ score (R+b^2) x := by
  have a : |(1-p)*y| ≤ b := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr q.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ q.1)).trans h
  have d : |-(p*y)| ≤ b := by
    rw [abs_neg,abs_mul,abs_of_nonneg q.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) q.2).trans h
  rw [sub_eq_add_neg x]
  exact (add_le_add (mul_le_mul_of_nonneg_left (score_next (x:=x) r a) q.1)
    (mul_le_mul_of_nonneg_left (score_next (x:=x) r d) (sub_nonneg.mpr q.2))).trans_eq (by ring)

variable {ι κ : Type} {S : Finset ι} {K : Finset κ}

theorem select (q : p ∈ Icc (0:ℝ) 1) {a : ι → κ → ℝ}
    (h : ∀ i ∈ S, ∀ j ∈ K, |a i j| ≤ b) (x : κ → ℝ) :
    ∃ T ⊆ S, (∑ j ∈ K, (x j + (∑ i ∈ T, a i j) - p*(∑ i ∈ S, a i j))^4) ≤
      ∑ j ∈ K, score (S.card*b^2) (x j) := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty =>
    exact ⟨∅,Finset.empty_subset _,by simp [score]⟩
  | @insert i S n ih =>
    let u := fun j => x j + (1-p)*a i j
    let w := fun j => x j - p*a i j
    let R : ℝ := S.card*b^2
    let V := ∑ j ∈ K, score ((insert i S).card*b^2) (x j)
    have g : p*(∑ j ∈ K, score R (u j)) + (1-p)*(∑ j ∈ K, score R (w j)) ≤ V := by
      unfold V
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.card_insert_of_notMem n,
        Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact Finset.sum_le_sum fun j hj =>
        score_step (by unfold R; positivity : 0 ≤ R) (h i (Finset.mem_insert_self ..) _ hj) q
    have k := ih (fun m hm => h m (Finset.mem_insert_of_mem hm))
    by_cases y : (∑ j ∈ K, score R (u j)) ≤ V
    · obtain ⟨T,s,e⟩ := k u
      refine ⟨insert i T,Finset.insert_subset_insert i s,le_trans ?_ (e.trans y)⟩
      apply le_of_eq
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_insert (mt (@s i) n),Finset.sum_insert n]
      unfold u
      ring
    have z : (∑ j ∈ K, score R (w j)) ≤ V := by
      by_contra! f
      have d := mul_lt_mul_of_pos_left (a:=p) (not_le.mp y)
      rcases q.1.eq_or_lt with m|m
      · rw [← m] at g
        linarith
      exact (lt_irrefl V) (calc
        V = p*V+(1-p)*V := by ring
        _ < _ := add_lt_add_of_lt_of_le (d m)
          (mul_le_mul_of_nonneg_left f.le (sub_nonneg.mpr q.2))
        _ ≤ V := g)
    obtain ⟨T,s,e⟩ := k w
    refine ⟨T,s.trans (Finset.subset_insert ..),le_trans ?_ (e.trans z)⟩
    apply le_of_eq
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_insert n]
    unfold w
    ring

theorem rounded (q : p ∈ Icc (0:ℝ) 1) {a : ι → κ → ℝ} {ε : ℝ}
    (h : ∀ i ∈ S, ∀ j ∈ K, |a i j| ≤ b) (e : 0 < ε)
    (small : K.card * (4*(S.card*b^2)^2) ≤ ε^4) :
    ∃ T ⊆ S, ∀ j ∈ K, |(∑ i ∈ T, a i j) - p*(∑ i ∈ S, a i j)| ≤ ε := by
  obtain ⟨T,s,k⟩ := select q h (fun _ => 0)
  simp only [score,zero_add,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,
    Finset.sum_const,nsmul_eq_mul] at k
  refine ⟨T,s,fun j hj => ?_⟩
  have g := (Finset.single_le_sum (s:=K) (f:=fun j =>
    ((∑ i ∈ T, a i j) - p*(∑ i ∈ S, a i j))^4) (fun _ _ => by positivity) hj).trans (k.trans small)
  exact le_of_pow_le_pow_left₀ (n:=4) (by norm_num) e.le (by rwa [show (4:ℕ) = 2*2 by norm_num,pow_mul,sq_abs,← pow_mul])

end Balancing

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
