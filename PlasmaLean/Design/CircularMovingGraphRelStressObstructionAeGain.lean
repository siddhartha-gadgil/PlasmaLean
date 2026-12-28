/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionAeMasks

/-! # A uniform positive normalized signal from a uniformly good patch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {D O U W : Set Space} {z X : Space} {M h δ : ℝ} {g : Space → ℝ}

variable {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

/-- On a time slice on which the scalar is uniformly close to launch,
the interior gain pays for the exterior error and the geometric mismatch.
No exceptional set of physical points is pulled back without a null-set
preservation argument. -/
theorem normalized_gain {A : Set Space} {R E η d : ℝ}
    (o : IsOpen W) (b : Balance W 10 M ρ S J) (d' : IsCompact D)
    (c : ContDiff ℝ ∞ g) (k : HasCompactSupport g)
    (s : tsupport g ⊆ ball (0:Space) 1) (n : ∀ x, 0 ≤ g x)
    (p : 0 < h) (q : ball z h ⊆ W ∩ U) (pe : 0 ≤ E) (pη : 0 ≤ η) (pd : 0 < δ)
    (r : ∀ y ∈ tsupport g, g y*(δ/2) + ‖fderiv ℝ g y‖*M ≤ R)
    (gain : ∀ y ∈ D, ∀ V : Space, ‖V‖ ≤ M → δ ≤ ⟪X,V⟫ →
      g y*(δ/2) ≤ fderiv ℝ g y V)
    (a : MeasurableSet A) (u : A ⊆ tsupport g)
    (eq : ∀ y ∈ tsupport g, y ∉ A → (y ∈ D ↔ z+h • y ∈ O))
    (budget : d + (∫ x, ‖fderiv ℝ g x‖)*(E*η) + volume.real A * R ≤
      (∫ y in D, g y)*(δ/2))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10)
    (good : ∀ᵐ x ∂volume, x ∈ U →
      (x ∈ O → δ ≤ ⟪X,J t x⟫) ∧ (x ∉ O → ‖J t x‖ ≤ E*η)) :
    d ≤ ∫ y, fderiv ℝ g y (J t (z+h • y)) := by
  obtain ⟨v,l⟩ := normal_bound o b s p (q.trans inter_subset_left) ht
  have w : ∀ᵐ y ∂volume, y ∈ tsupport g → y ∉ A →
      (y ∈ D → g y*(δ/2) ≤ fderiv ℝ g y (J t (z+h • y))) ∧
      (y ∉ D → ‖J t (z+h • y)‖ ≤ E*η) := by
    filter_upwards [(blow_up z p).1.ae good,l] with y i j hy sy
    have x : z+h • y ∈ ball z h := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg p.le]
      exact mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp (s hy))
    obtain ⟨f,g⟩ := i (q x).2
    exact ⟨fun z => gain y z _ (j hy) (f ((eq y hy sy).mp z)),
      fun z => g (mt (eq y hy sy).mpr z)⟩
  have j := detector_loss d' c k v l n pη pe (half_pos pd).le r a u w
  linarith only [budget,j]

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
