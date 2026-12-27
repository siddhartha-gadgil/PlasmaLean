/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTimeBound

/-! # Lipschitz representatives of weak planar moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

variable {T x : ℝ} {f r : ℝ × ℝ → ℝ}

structure Moment (T x : ℝ) (f r : ℝ × ℝ → ℝ) : Prop where
  nonneg : 0 ≤ T
  values : Integrable f (Planar.slab T)
  source : Integrable r (Planar.slab T)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖sectionMean r t‖ ≤ C
  law : sectionMean f =ᵐ[volume.restrict (Ioc 0 T)] representative x (sectionMean r)

theorem Dual.moment (d : Dual T x f r) (p : 0 ≤ T)
    {h : ℝ → ℝ} (i : Integrable h)
    (b : ∀ᵐ z ∂Planar.slab T, ‖f z‖ ≤ h z.2 ∧ ‖r z‖ ≤ h z.2) :
    Moment T x f r := by
  have k : Integrable (fun y => h y.2) (Planar.slab T) := by
    have j : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
    simpa only [one_mul,Planar.slab] using
      (integrable_const (μ:=volume.restrict (Ioc 0 T)) (1:ℝ)).mul_prod i
  obtain ⟨j,l⟩ := d.integrable k b
  refine ⟨p,j,l,⟨|∫ s, h s|,abs_nonneg _,?_⟩,d.path p j l⟩
  filter_upwards [Measure.ae_ae_of_ae_prod b] with t a
  exact (norm_integral_le_of_norm_le i (a.mono fun _ h => h.2)).trans (le_abs_self _)

theorem Moment.derivative (d : Moment T x f r) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), HasDerivAt (representative x (sectionMean r))
      (sectionMean r t) t :=
  rep_derivative _ d.nonneg d.source.integral_prod_left

theorem rep_lipschitz (x : ℝ) {r : ℝ → ℝ} (p : 0 ≤ T) (j : IntegrableOn r (Ioc 0 T))
    (b : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖r t‖ ≤ C) :
    ∃ K, LipschitzOnWith K (representative x r) (Icc 0 T) := by
  obtain ⟨C,c,b⟩ := b
  have u := ae_restrict_iff' measurableSet_Ioc |>.mp b
  refine ⟨⟨C,c⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro s hs t ht
  have i := (intervalIntegrable_iff_integrableOn_Ioc_of_le p).mpr j
  have st : Ι t s ⊆ Ioc 0 T := Ioc_subset_Ioc (le_min ht.1 hs.1) (max_le ht.2 hs.2)
  have q : ‖∫ z in t..s, r z‖ ≤ C * |s-t| :=
    intervalIntegral.norm_integral_le_of_norm_le_const_ae (u.mono fun _ a h => a (st h))
  have w := intervalIntegral.integral_add_adjacent_intervals
    (i.mono_set (show [[(0:ℝ),t]] ⊆ [[(0:ℝ),T]] by
      rw [uIcc_of_le ht.1,uIcc_of_le p]
      exact Icc_subset_Icc_right ht.2))
    (i.mono_set (show [[t,s]] ⊆ [[(0:ℝ),T]] by
      rw [uIcc_of_le p]
      exact Icc_subset_Icc (le_min ht.1 hs.1) (max_le ht.2 hs.2)))
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le hs.1] at w
  rw [dist_eq_norm,representative,representative,add_sub_add_left_eq_sub,
    prefixIntegral,prefixIntegral,← w,add_sub_cancel_left,Real.dist_eq]
  exact q

theorem Moment.lipschitz (d : Moment T x f r) :
    ∃ K, LipschitzOnWith K (representative x (sectionMean r)) (Icc 0 T) :=
  rep_lipschitz x d.nonneg d.source.integral_prod_left d.bound

variable {T e L C D : ℝ} {P : Parameters} {d : Calibrated}
    {ν : Fin 6 → Space → ℝ} {E B : ℝ × ℝ → Space} {u₀ : ℝ → Cell}
    {g : Fin 6 → ℝ × ℝ → Space → ℝ} {f : Species.Momentum → ℝ} {ψ : ℝ → ℝ}

theorem moment (p : 0 ≤ T) (w : Kinetic.Tested T e L d P ν E B u₀ g)
    (b : Kinetic.Bounds T C L P u₀ g)
    (bd : ∀ᵐ z ∂Planar.slab T, ‖E z‖ ≤ D ∧ ‖B z‖ ≤ D)
    (rate : ∀ i, ∃ M, AngleTest.Rate (L+1) M (ν i))
    (hf : Kinetic.Probe f) (s : ContDiff ℝ 1 ψ) (k : HasCompactSupport ψ) :
    Moment T (start u₀ f ψ) (state L g f ψ) (drift e L d P ν E B g f ψ) := by
  obtain ⟨_,i,h⟩ := bound b bd rate d e hf s k
  exact (dual w hf s k).moment p i h

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
