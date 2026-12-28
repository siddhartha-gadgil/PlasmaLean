/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnarMass

/-! # Identifying the stopped kinetic inventory independently of representatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction
open PlanarResponse PlanarResponse.Opening
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Transit

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet Pulse.Discrepancy.Comparison
variable {J : Set Space} {F G : Fin 6 → XP → ℝ} {A : ℕ → Fin 6 → XP → ℝ}

variable {G₀ : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {f : ℕ → ℝ → Total} {T₀ : ℕ → ℝ} {b : ℕ → Space} {η : ℕ → ℕ}
    {g : Fin 6 → Spacetime → Space → ℝ} {S : ℝ}
    {s : Rel.Transfer.Sensors}

theorem stock_represents (sample : Pulse.Sample T₀ f S L C b s par G₀ η g)
    {n : ℕ} (ht : T < T₀ (η n)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space,
      densityOf carrierWeight L (centeredPhase T₀ G₀ b η n) (WithLp.toLp 2 (t,x)) =
        kineticCarriers L (f (η n) t) (x + b (η n)) := by
  have rep (i : Fin 6) : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space, ∀ᵐ p : Space,
      G₀ i (η n) (WithLp.toLp 2 (t,x)) p = f (η n) t (x,i,p) :=
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.le) le_rfl)
      (sample.represents i (η n))
  filter_upwards [ae_all_iff.mpr rep,ae_restrict_mem measurableSet_Ioc] with t r h
  have hs (i) : ∀ᵐ x : Space, ∀ᵐ p : Space,
      G₀ i (η n) (WithLp.toLp 2 (t,x+b (η n))) p = f (η n) t (x+b (η n),i,p) :=
    (measurePreserving_add_right volume (b (η n))).quasiMeasurePreserving.ae (r i)
  filter_upwards [ae_all_iff.mpr hs] with x hx
  unfold densityOf kineticCarriers
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (hx i)] with p hp
  have time : WithLp.fst (WithLp.toLp 2 (t,x)) ∈ Ioo 0 (T₀ (η n)) :=
    ⟨h.1,h.2.trans_lt ht⟩
  have mv : Pulse.move (b (η n)) (WithLp.toLp 2 (t,x)) =
      WithLp.toLp 2 (t,x+b (η n)) := by
    simp [Pulse.move,Pulse.offset,← WithLp.toLp_add]
  simp only [centeredPhase,aligned_eq time,centered,mv,hp]


theorem amount_eq (sample : Pulse.Sample T₀ f S L C b s par G₀ η g)
    {k : ℕ} (ht : T < T₀ (η k)) (compact : IsCompact J)
    (fin : FinitePhase T L J (centeredPhase T₀ G₀ b η k)) :
    amount T L J (b (η k)) (f (η k)) =
      ∫ x, densityOf carrierWeight L (centeredPhase T₀ G₀ b η k) x ∂Maxwell.tube T J := by
  rw [Actual.cylinder_eq compact (density_int fin _)]
  refine (integral_congr_ae ?_).symm
  filter_upwards [stock_represents sample ht] with t h
  exact integral_congr_ae (ae_restrict_of_ae h)


end Transit

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
