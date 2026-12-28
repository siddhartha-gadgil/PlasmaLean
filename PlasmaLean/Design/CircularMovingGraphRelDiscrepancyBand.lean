/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyFirst
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyGradient

/-! # Return to a punctured ball before removing the comparison smoothing -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
open Average (Spacetime)

namespace Discrepancy

namespace Comparison

open Sample Transport

variable {A L R ρ C : ℝ} {D : Set Space} {φ χ : Weight}
    {m q : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ}
    {F Q : Fin 6 → Spacetime → Space → ℝ} {U : Spacetime → Values}

/-- Momentum region for the compact approximations. The exterior radius
need not equal the particle cap. -/
def band (ρ R : ℝ) : Set Space := {p | ‖p‖ ∈ Icc ρ R}

theorem band_subset (ρ R : ℝ) : band ρ R ⊆ closedBall 0 R :=
  fun _ h => mem_closedBall_zero_iff.mpr h.2

theorem band_compact (ρ R : ℝ) : IsCompact (band ρ R) :=
  (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
    (band_subset ρ R)

structure RingTest (A : ℝ) (D : Set Space) (ρ R : ℝ) (φ : Weight) : Prop where
  probe : Local A D R φ
  positive : 0 < ρ
  supp : ∀ i, tsupport (φ i) ⊆ univ ×ˢ (D ×ˢ band ρ R)

theorem Local.ring (w : Local A D R φ) : ∃ ρ, RingTest A D ρ R φ := by
  obtain ⟨ρ,h,j⟩ := w.hole
  refine ⟨ρ,w,h,fun i => closure_minimal ?_
    (isClosed_univ.prod (w.closed.isClosed.prod (band_compact ρ R).isClosed))⟩
  intro z hz
  have g := (w.support i (subset_tsupport (φ i) hz)).2
  exact ⟨mem_univ _,g.1,le_of_not_gt (fun l => hz (j i z l)),mem_closedBall_zero_iff.mp g.2⟩

variable (w : RingTest A D ρ R φ)
include w

theorem RingTest.outside (i : Fin 6) (y : XP) (e : y.2 ∉ band ρ R) :
    unpack y ∉ tsupport (φ i) := fun h => e (w.supp i h).2.2

theorem RingTest.adjoint_zero (m q : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ)
    (U : Spacetime → Values) (i : Fin 6) (y : XP) (e : y.2 ∉ band ρ R) :
    adjointLimit m q rate U φ i y = 0 := by
  have a := w.outside i y e
  have b : φ i =ᶠ[𝓝 (unpack y)] (0 : ℝ × Point → ℝ) := by
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds a] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  have l := Column.Sheet.Coordinates.lap_local b
  change fderiv ℝ (φ i) (unpack y) _ +
    rate i ‖y.2‖ * AngleTest.lap (Column.Change.Wedge.Remove.sliceP (φ i) (unpack y)) (unpack y).2.2 = 0
  rw [fderiv_of_notMem_tsupport ℝ a,l]
  simp [AngleTest.lap,AngleTest.curve,Column.Change.Wedge.Remove.sliceP,Function.comp_def]

abbrev shell (A : ℝ) (D : Set Space) (ρ R : ℝ) := sectionMeasure A D (band ρ R)

theorem RingTest.residual (Q : Fin 6 → Spacetime → Space → ℝ) (J : Fin 6 → XP → ℝ) :
    residualCost (zone A D R) φ Q J = residualCost (shell A D ρ R) φ Q J := by
  apply Finset.sum_congr rfl
  intro i _
  refine (section_extend (F:=fun y => test φ i y * |Q i y.1 y.2 - J i y|)
    (band_compact ρ R).measurableSet (band_subset ρ R) ?_).2.symm
  exact ae_of_all _ fun y e => mul_eq_zero_of_left
    (image_eq_zero_of_notMem_tsupport (w.outside i y e)) _

theorem RingTest.profile (H : Fin 6 → Spacetime → Space → ℝ) (χ : Weight)
    (m q : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ) (U : Spacetime → Values) :
    profileCost (zone A D R) H χ (adjointLimit m q rate U φ) =
      profileCost (shell A D ρ R) H χ (adjointLimit m q rate U φ) := by
  apply Finset.sum_congr rfl
  intro i _
  refine (section_extend (F:=fun y => |adjointLimit m q rate U φ i y| * distanceTo H χ i y)
    (band_compact ρ R).measurableSet (band_subset ρ R) ?_).2.symm
  filter_upwards with y e
  rw [w.adjoint_zero m q rate U i y e,abs_zero,zero_mul]

end Comparison

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
