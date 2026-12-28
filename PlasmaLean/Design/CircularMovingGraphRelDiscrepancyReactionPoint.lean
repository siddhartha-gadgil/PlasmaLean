/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyReaction

/-! # Fiberwise source comparison on arbitrary compact momentum windows -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Transfer Kernel.Local.Reaction Column.Change
open Average (Spacetime)
open scoped ENNReal
open Column.Sheet Column

variable {A L ε : ℝ} {D : Set Space} {V : Fin 6 → ℝ → ℝ}
    {ψ : Spacetime → ℝ} {φ : Fin 6 → XP → ℝ}

variable {T e M P B Z : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (c : Coordinates) (r : Realization T e M P B Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {s : Sensors}
    {F G : Fin 6 → Spacetime → Space → ℝ}


def difference (F G : Fin 6 → Spacetime → Space → ℝ) (i : Fin 6) (z : XP) :=
  |F i z.1 z.2 - G i z.1 z.2|

theorem full_gap {f g : Fin 6 → Space → ℝ} (z : Spacetime)
    (off : ∀ i p, p ∉ closedBall (0:Space) L → f i p = 0)
    (out : ∀ i p, p ∉ closedBall (0:Space) L → g i p = 0) :
    (∑ i, ∫ p in closedBall (0:Space) L, probe ψ V i (z,p) * |f i p - g i p|) =
      ψ z * Comparison.gap V g f := by
  rw [Comparison.gap,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Comparison.distW,← integral_const_mul]
  symm
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=closedBall (0:Space) L)
    (fun p k => by simp [off i p k,out i p k])]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro p _
  simp only [probe,mul_assoc]
  rw [abs_sub_comm]

theorem sub_gap {J : Set Space} {f g : Fin 6 → Space → ℝ} (z : Spacetime)
    (q : 0 ≤ ψ z) (w : ∀ i, Variation.Weight ε (V i)) (p : 0 < ε)
    (j : ∀ i, Integrable (f i)) (k : ∀ i, Integrable (g i))
    (b : ∀ i, ∀ᵐ u ∂volume.restrict J,
      φ i (z,u) ∈ Icc 0 (probe ψ V i (z,u))) :
    (∑ i, ∫ p in J, φ i (z,p) * |f i p - g i p|) ≤
      ψ z * Comparison.gap V g f := by
  rw [Comparison.gap,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Comparison.distW,← integral_const_mul]
  have a := (Comparison.weighted_int (w i) p (k i) (j i)).const_mul (ψ z)
  refine le_trans ?_ (integral_mono_measure (Measure.restrict_le_self (s:=J))
    (ae_of_all _ fun u => mul_nonneg q (mul_nonneg ((w i).nonneg _) (abs_nonneg _))) a)
  refine integral_mono_of_nonneg ((b i).mono fun u h => mul_nonneg h.1 (abs_nonneg _))
    a.restrict ?_
  filter_upwards [b i] with u h
  simp only [← mul_assoc]
  rw [abs_sub_comm]
  exact mul_le_mul_of_nonneg_right h.2 (abs_nonneg _)

theorem reaction_pointwise (s : Sensors) (src : SourceRep T L d par (linePhase r.b r.g) Q) :
    ∃ K ≥ 0, ∀ᵐ x ∂volume.restrict (Pulse.slab T),
      ∀ {J : Set Space} {ε : ℝ} {V : Fin 6 → ℝ → ℝ} {u : Cell} {f g : Fin 6 → Space → ℝ}
        {ψ : Spacetime → ℝ} {φ : Fin 6 → XP → ℝ},
      (∀ i, Variation.Weight ε (V i)) → 0 < ε → ε ≤ 1 → 0 ≤ ψ x →
      Kinetic.Packed par s.v.M L u →
      (∀ i, f i =ᵐ[volume] Comparison.slot u i) →
      (∀ i, g i =ᵐ[volume] Comparison.output d par u i) →
      (∀ i p, p ∉ closedBall (0:Space) L → f i p = 0) →
      (∀ i, ∀ᵐ p ∂volume.restrict J,
        φ i (x,p) ∈ Icc 0 (probe ψ V i (x,p))) →
      (∑ i, ∫ p in J, φ i (x,p) * |g i p - c.source Q i x p|) ≤
        K * ∑ i, ∫ p in closedBall (0:Space) L, probe ψ V i (x,p) *
          |f i p - c.phase r i x p| := by
  obtain ⟨K,p,h⟩ := c.comparison_any r s.v.M L src
  refine ⟨K,p,?_⟩
  filter_upwards [h,c.packed_ae r,c.source_ae r src] with x m n a
  intro J ε V u f g ψ φ w e l j k b d' off z
  have i₁ (i) : Integrable (g i) := (Comparison.output_int k d i).congr (d' i).symm
  have i₂ (i) : Integrable (c.source Q i x) := (Comparison.output_int n d i).congr
    (Filter.EventuallyEq.symm (a i))
  rw [full_gap x off (fun i => c.phase_off r i x),mul_left_comm]
  exact (sub_gap x j w e i₁ i₂ z).trans (mul_le_mul_of_nonneg_left (m w e l k b d') j)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy
