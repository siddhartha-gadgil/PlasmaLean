/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPerturbMoment
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorAgreement
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventoryBounds

/-! # Exact low moments of the perturbed two-zone launch, at every position -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
open Fields Set Filter Topology Metric MeasureTheory
open Bath.Burn.Rel Flight Flight.Species Mild

open Column PlanarCap

variable {D : Set Space} {δ : ℝ} {α : Kernel.Preparation} {κ N : ℝ}
    {X : Kernel.Zone α κ 1} {Y : Kernel.Zone α κ 0.9}
    {I O : Set Space} (a : Profile D δ)

/-- The compact support, continuity and radial symmetry here are those
of the exact packet representative, before applying the perturbation. -/
structure Round (u : Space → ℝ) : Prop where
  cont : Continuous u
  supp : HasCompactSupport u
  radial : ∀ p q, ‖p‖ = ‖q‖ → u p = u q

theorem packet_round (X : Kernel.Zone α κ N) (i : Fin 6) :
    Round (fun p => distribution X N (i,p)) := by
  refine ⟨(dist_cont X N).comp (continuous_const.prodMk continuous_id),?_,?_⟩
  · exact (packets X i).k.mul_left
  intro p q h
  rw [Pulse.Discrepancy.Exterior.start_value (inventory X),
    Pulse.Discrepancy.Exterior.start_value (inventory X)]
  exact (inventory X).radial i 0 _ _ h

theorem round (X : Kernel.Zone α κ 1) (Y : Kernel.Zone α κ 0.9)
    (I O : Set Space) (x : Space) (i : Fin 6) :
    Round (fun p => particles X Y 1 I O (x,i,p)) := by
  by_cases d : x ∈ I
  · simpa [particles,d] using packet_round X i
  by_cases e : x ∈ O
  · simpa [particles,d,e] using packet_round Y i
  simp only [particles,d,e,ite_false]
  exact ⟨continuous_const,HasCompactSupport.zero,fun _ _ _ => rfl⟩

def Moments (f g : Phase → ℝ) : Prop :=
  ∀ (x : Space) (i : Fin 6),
    LowMoments (fun p => f (x,i,p)) (fun p => g (x,i,p)) ∧
    ∀ W : Space → ℝ, Continuous W →
      Integrable (fun p => f (x,i,p)*W p) ∧ Integrable (fun p => g (x,i,p)*W p)

theorem Profile.moments (X : Kernel.Zone α κ 1) (Y : Kernel.Zone α κ 0.9)
    (I O : Set Space) :
    Moments (particles X Y 1 I O) (a.apply (particles X Y 1 I O)) := by
  intro x i
  obtain ⟨c,k,p⟩ := round X Y I O x i
  exact ⟨a.low x i c k p,fun _ g =>
    ⟨(c.mul g).integrable_of_hasCompactSupport k.mul_right,a.weighted_integrable x i c k g⟩⟩

theorem Profile.neutral (X : Kernel.Zone α κ 1) (Y : Kernel.Zone α κ 0.9)
    (I O : Set Space) (x : Space) (e : ℝ) :
    (∫ y, a.apply (particles X Y 1 I O) (x,y)*charges e y.1 ∂Species.μ) = 0 := by
  let f := particles X Y 1 I O
  have c : Continuous (fun y : Species.Momentum => f (x,y)) := by
    by_cases d : x ∈ I
    · simpa [f,particles,d] using dist_cont X 1
    by_cases o : x ∈ O
    · simpa [f,particles,d,o] using dist_cont Y 0.9
    simp [f,particles,d,o]
    exact continuous_const
  have k : HasCompactSupport (fun y : Species.Momentum => f (x,y)) := by
    by_cases d : x ∈ I
    · simpa [f,particles,d] using dist_compact X 1
    by_cases o : x ∈ O
    · simpa [f,particles,d,o] using dist_compact Y 0.9
    simp [f,particles,d,o]
    exact HasCompactSupport.zero
  have q : Continuous (fun y : Species.Momentum => charges e y.1) :=
    (continuous_of_discreteTopology : Continuous (charges e)).comp continuous_fst
  have b : Integrable (fun y => f (x,y)*charges e y.1) Species.μ :=
    (c.mul q).integrable_of_hasCompactSupport k.mul_right
  have w : Measurable (fun y => 1 + a.weight (x,y)) :=
    measurable_const.add (a.meas.comp (by fun_prop))
  have r : Integrable (fun y => a.apply f (x,y)*charges e y.1) Species.μ := by
    simp only [apply,mul_assoc]
    refine b.bdd_mul w.aestronglyMeasurable (c:=1+δ) (Eventually.of_forall fun y => ?_)
    exact (norm_add_le ..).trans (add_le_add (norm_one (α:=ℝ)).le (a.bound _))
  have eq : (∫ y, a.apply f (x,y)*charges e y.1 ∂Species.μ) =
      ∫ y, f (x,y)*charges e y.1 ∂Species.μ := by
    rw [integral_prod _ r,integral_prod _ b,integral_count,integral_count]
    exact Finset.sum_congr rfl fun i _ =>
      ((a.moments X Y I O x i).1 (fun _ => charges e i) continuous_const (fun _ _ _ => rfl)).1
  rw [eq]
  by_cases d : x ∈ I
  · simpa [f,particles,d] using dist_neutral X 1 e
  by_cases o : x ∈ O
  · simpa [f,particles,d,o] using dist_neutral Y 0.9 e
  simp [f,particles,d,o]

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
