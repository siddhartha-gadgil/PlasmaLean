/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxSample

/-! # A separated kinetic test and its exact measured moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Rel.Kernel.Local.Reaction Rel.Transfer Rel.Average Sample Transport
open Conduction.Transit.Heat

variable {a h : Space → ℝ} {B M Q t : ℝ} {i : Fin 6}

/-- The momentum gate will be built into h, so no auxiliary cutoff
occurs in the streaming term. -/
def trial (i : Fin 6) (a h : Space → ℝ) : Weight :=
  fun j z => if j = i then (Spatial.clock z.1 * a z.2.1) * h z.2.2 else 0

theorem regular (i : Fin 6) (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (ch : ContDiff ℝ ∞ h) (kh : HasCompactSupport h) :
    Test (trial i a h) ∧ ∀ j, ContDiff ℝ 2 (trial i a h j) := by
  have c (j) : ContDiff ℝ 2 (trial i a h j) := by
    unfold trial
    by_cases e : j = i
    · simp only [ite_eq_left e]
      exact ((Spatial.clock.contDiff.comp contDiff_fst).mul
        ((ca.of_le (by simp)).comp contDiff_snd.fst)).mul
          ((ch.of_le (by simp)).comp contDiff_snd.snd)
    simp [e,contDiff_const]
  refine ⟨⟨fun j => (c j).continuous,fun j => ?_⟩,c⟩
  apply HasCompactSupport.intro (Spatial.clock.hasCompactSupport.prod (ka.prod kh))
  intro z hz
  by_contra k
  unfold trial at k
  split at k
  · exact hz ⟨subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul k)),
      subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul k)),
      subset_tsupport _ (right_ne_zero_of_mul k)⟩
  exact k rfl

theorem trial_near (ht : t ∈ Icc (0:ℝ) 10) (i : Fin 6) (a h : Space → ℝ)
    (x p : Space) :
    trial i a h i =ᶠ[𝓝 (t,x,p)] fun z => a z.2.1 * h z.2.2 := by
  have l : dist t 0 < Spatial.clock.rIn := by
    rw [dist_zero_right,Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt (by norm_num [Spatial.clock])
  filter_upwards [(continuousAt_fst (p:=(t,x,p))).preimage_mem_nhds
    (closedBall_mem_nhds_of_mem l)] with z hz
  simp only [trial,ite_true,Spatial.clock.one_of_mem_closedBall hz,one_mul]

theorem cell_test (ht : t ∈ Icc (0:ℝ) 10) (x : Space)
    (f : Species.Momentum → ℝ) (i : Fin 6) (a h : Space → ℝ) :
    (∫ y, f y * cellTest (trial i a h) (WithLp.toLp 2 (t,x)) y ∂Species.μ) =
      a x * ∫ p, f (i,p) * h p := by
  rw [← placed,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rcases y with ⟨j,p⟩
  by_cases l : j = i
  · subst j
    change f (i,p) * trial i a h i (t,x,p) = _
    rw [(trial_near ht i a h x p).eq_of_nhds]
    simp only [place,ite_true]
    ring
  simp [cellTest,trial,place,l]

theorem measured_eq (ht : t ∈ Icc (0:ℝ) 10) (f : ℝ → Space → Cell)
    (i : Fin 6) (a h : Space → ℝ) :
    measured f (trial i a h) t = moment i a h f t := by
  exact integral_congr_ae (ae_of_all _ fun x => cell_test ht x (f t x) i a h)

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
