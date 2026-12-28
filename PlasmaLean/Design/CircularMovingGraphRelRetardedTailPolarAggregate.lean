/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailPolarTime

/-! # Uniform lateral budget for all species together -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Tail
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet MaxwellGroup.Kirchhoff Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Discrepancy.Uniform Discrepancy.Comparison Rel.Kernel.Local.Reaction
variable {X : Fin 6 → Spacetime → Space → ℝ} {T A B L : ℝ}


theorem aggregate_bound (p : 0 ≤ B) (z : Space × ℝ) :
    aggregate L A B X z ∈ Icc 0 (6*boundAt L B) := by
  exact ⟨Finset.sum_nonneg fun i _ => (cut_bound p i z).1,
    (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (cut_bound (X:=X) (L:=L)
      (A:=A) p i z).2)).trans_eq (by simp)⟩

theorem aggregate_meas (m : ∀ i, Measurable (Function.uncurry (X i))) :
    Measurable (aggregate L A B X) := Finset.measurable_fun_sum _ fun i _ => cut_meas (m i)

theorem aggregate_ae (p : 0 ≤ B) (m : ∀ i, Measurable (Function.uncurry (X i)))
    (box : ∀ i, ∀ᵐ y ∂Discrepancy.phase T L, X i y.1 y.2 ∈ Icc 0 B)
    {ε : ℝ}
    (tiny : ∀ i, ∀ᵐ z ∂volume.restrict (ball (0:Space) 3 ×ˢ Icc 0 T),
      discrepancy (portion L A X i) z ≤ ε) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂volume.restrict (ball (0:Space) 3),
      discrepancy (aggregate L A B X) (x,t) ≤ 6*ε := by
  have a (i) : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂volume.restrict (ball (0:Space) 3),
      discrepancy (cut L A B X i) (x,t) ≤ ε := by
    have j := tiny i
    rw [Measure.volume_eq_prod,← Measure.prod_restrict] at j
    have g := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae j)
    filter_upwards [g,cut_side p m box i] with t ht e
    filter_upwards [ht,e] with x hx v
    exact v.trans_le hx
  filter_upwards [ae_all_iff.mpr a] with t ht
  filter_upwards [ae_all_iff.mpr ht] with x hx
  have : IsFiniteMeasure (volume.restrict (ball x t)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have k (i) : IntegrableOn (fun y => cut L A B X i (y,t-‖y-x‖)) (ball x t) :=
    Integrable.of_bound ((cut_meas (m i)).comp (by fun_prop :
      Measurable (fun y => (y,t-‖y-x‖)))).aestronglyMeasurable (boundAt L B)
      (ae_of_all _ fun _ => (Real.norm_of_nonneg (cut_bound p _ _).1).trans_le (cut_bound p _ _).2)
  unfold discrepancy aggregate
  rw [integral_finsetSum _ (fun i _ => k i)]
  exact (Finset.sum_le_sum (fun i _ => hx i)).trans_eq (by simp)

theorem mass_ae {f : ℝ → Total} {b : Space} (p : 0 ≤ B)
    (box : ∀ i, ∀ᵐ y ∂Discrepancy.phase T L, X i y.1 y.2 ∈ Icc 0 B)
    (cap : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂Species.ν, z.2.2 ∉ closedBall 0 L → f t z = 0)
    (r : ∀ᵐ t ∂volume.restrict (Ioc 0 T), At b (f t) (Discrepancy.Comparison.read X t)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space,
      mass A (f t) (x+b) = aggregate L A B X (x,t) := by
  filter_upwards [cut_time (A:=A) p box,r,ae_restrict_mem measurableSet_Ioc] with t ht rt et
  have a := (measurePreserving_add_right volume b).quasiMeasurePreserving
  filter_upwards [ht,rt,a.ae (L1.integrable_coeFn (f t)).prod_right_ae,
    a.ae (Measure.ae_ae_of_ae_prod (cap t (Ioc_subset_Icc_self et)))] with x e v u l
  exact (mass_portion (X:=X) (x:=x) (b:=b) (t:=t) u l v).trans
    (Finset.sum_congr rfl fun i _ => (e i).symm)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Tail
