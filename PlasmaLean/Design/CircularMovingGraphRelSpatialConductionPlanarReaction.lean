/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarOdd

/-! # Odd reaction moments vanish at leading order -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

theorem skew_output (par : Parameters) (d : Calibrated) (C L : ℝ) (pc : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {g : Densities} {z : ℝ × ℝ}, PhaseBox C g →
      Kinetic.Packed par C L (cellsOf L g z) → ∀ i : Fin 6,
        skew (Comparison.output d par (cellsOf L g z) i) ≤
          K * ∑ j, skew (Change.density L g j z) := by
  obtain ⟨K,k,b⟩ := Sheet.comparison par d C L pc
  refine ⟨K,k,?_⟩
  intro g z a h i
  let Q := Comparison.output d par (cellsOf L g z)
  have x := b halfTurn (ε:=1) (V:=fun _ _ => 1) (F:=fun j => Change.density L g j z)
    (G:=fun j => Change.density L g j z) (Q:=Q) (Z:=Q)
    (fun _ => Or.inr rfl) zero_lt_one le_rfl h h (fun j => (Change.density_slot a j L z).symm)
    (fun j => (Change.density_slot a j L z).symm) (fun _ => EventuallyEq.rfl)
    (fun _ => EventuallyEq.rfl)
  simp only [Comparison.gap,Comparison.distW,Function.comp_apply,one_mul] at x
  apply le_trans _ x
  exact Finset.single_le_sum (f:=fun j => skew (Q j))
    (fun _ _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ i)

variable {g : Densities} {f : Space → ℝ}

theorem reaction_price (par : Parameters) (d : Calibrated) (a : Launch l L) (b : Launch r₀ L)
    (p : PhaseBox C g) (c : Continuous f) (k : HasCompactSupport f)
    (odd : ∀ p, f (halfTurn p) = -f p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℝ × ℝ, Kinetic.Packed par C L (cellsOf L g z) → ∀ i,
      |sourceMoment d par (place i f) (cellsOf L g z)| ≤ K*overall g (ballistic l r₀) L z := by
  have pc := ((p 0).2 0 0).1.trans ((p 0).2 0 0).2
  obtain ⟨K,pK,h⟩ := skew_output par d C L pc
  obtain ⟨A,v⟩ := k.exists_bound_of_continuous c
  have pa := (norm_nonneg _).trans (v 0)
  refine ⟨K*A,mul_nonneg pK pa,?_⟩
  intro z hz i
  rw [source_place]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  apply (odd_test (Comparison.output_int hz d i) c v odd).trans
  have u : (∑ j, skew (Change.density L g j z)) ≤ 2*overall g (ballistic l r₀) L z := by
    rw [overall,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => skew_phase a b p j z
  apply (mul_le_mul_of_nonneg_right
    ((h p hz i).trans (mul_le_mul_of_nonneg_left u pK)) pa).trans
  exact le_of_eq (by ring)

variable (r : Realization T e M P D Z L d par angle H l r₀)

theorem overall_limit (a : Launch l L) (b : Launch r₀ L)
    (law : ∀ i, ∃ α : ℝ, 0 ≤ α ∧ ∀ s, 0 < s → angle i s = α/s^3)
    (pz : 0 < Z) :
    Tendsto (fun h : ℝ => (∫ z in front h,
      overall (linePhase r.b r.g) (ballistic l r₀) L z) / h^2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A,l⟩ := ballistic_box l r₀
  simp_rw [fun h => (overall_int r.solution.bounds.phase l L h).2,Finset.sum_div]
  have w (i : Fin 6) := strong_limit r a b (law i).choose_spec.2
    (law i).choose_spec.1 r.pt pz
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => w i)

/-- This includes the nonlinear collision gain and all of the
radial control terms. No assumed symmetry of the actual phase is needed. -/
theorem reaction_limit (a : Launch l L) (b : Launch r₀ L)
    (law : ∀ i, ∃ α : ℝ, 0 ≤ α ∧ ∀ s, 0 < s → angle i s = α/s^3)
    (pz : 0 < Z) (i : Fin 6) (c : Continuous f) (k : HasCompactSupport f)
    (odd : ∀ p, f (halfTurn p) = -f p) :
    Tendsto (fun h : ℝ => (∫ z in front h, |sourceMoment d par (place i f)
      (cellsOf L (linePhase r.b r.g) z)|) / h^2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K,_,u⟩ := reaction_price par d a b r.solution.bounds.phase c k odd
  have v := (overall_limit r a b law pz).const_mul K
  rw [mul_zero] at v
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v
  · exact Eventually.of_forall fun _ =>
      div_nonneg (integral_nonneg fun _ => abs_nonneg _) (sq_nonneg _)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds r.pt)] with h ht
  change h < T at ht
  obtain ⟨A,t⟩ := ballistic_box l r₀
  have j := (overall_int r.solution.bounds.phase t L h).1.integrable
  rw [← mul_div_assoc,← integral_const_mul]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) (j.const_mul K)
  filter_upwards [ae_mono (front_le ht.le) r.solution.bounds.packed] with z hz
  exact u z hz i

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
