/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyComparison
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPatch

/-! # Localizing both sides of the comparison in a compact momentum window -/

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


/-- A smooth test in a compact spatial region and away from zero momentum.
The window itself includes zero and the entire physical momentum cap. -/
structure Local (A : ℝ) (D : Set Space) (R : ℝ) (φ : Weight) : Prop extends Probe A φ where
  closed : IsCompact D
  nonneg : ∀ i y, 0 ≤ φ i y
  support : ∀ i, tsupport (φ i) ⊆ univ ×ˢ (D ×ˢ closedBall 0 R)
  hole : ∃ ρ > 0, ∀ i y, ‖y.2.2‖ < ρ → φ i y = 0

theorem jump_zero (rate : Fin 6 → ℝ → ℝ) (δ t : ℝ) (x p : Space) (i : Fin 6)
    (h : ∀ v : Space, ‖v‖ = ‖p‖ → φ i (t,x,v) = 0) :
    jumpWeight rate δ φ i (t,x,p) = 0 := by
  have y (b : ℝ) (k : Turn) : φ i (t,x,Bath.turn b k p) = 0 :=
    h _ ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (turn_norm_sq _ _ _))
  simp [jumpWeight, AngleTest.operator, y, h p rfl]

variable (w : Local A D R φ)
include w

theorem Local.zero {x p : Space} (i : Fin 6) (t : ℝ) (h : (x,p) ∉ D ×ˢ closedBall 0 R) :
    φ i (t,x,p) = 0 :=
  image_eq_zero_of_notMem_tsupport fun l => h ((w.support i l).2)

theorem Local.dual_zero (m q : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ) (δ : ℝ)
    (U : Spacetime → Values) (t : ℝ) (i : Fin 6) {x p : Space}
    (h : (x,p) ∉ D ×ˢ closedBall 0 R) : dual m q rate δ U φ t i (x,p) = 0 := by
  have d : (t,x,p) ∉ tsupport (φ i) := fun l => h ((w.support i l).2)
  have j : jumpWeight rate δ φ i (t,x,p) = 0 := by
    apply jump_zero
    intro v hv
    apply w.zero
    exact fun e => h ⟨e.1,mem_closedBall_zero_iff.mpr (hv ▸ mem_closedBall_zero_iff.mp e.2)⟩
  simp [dual,advect,Transport.streaming,j,fderiv_of_notMem_tsupport ℝ d]

theorem Local.test_bound (i : Fin 6) : ∃ B, ∀ y, ‖test φ i y‖ ≤ B := by
  obtain ⟨B,h⟩ := (w.compact i).exists_bound_of_continuous (w.smooth i).continuous
  exact ⟨B, fun y => h (unpack y)⟩

theorem Local.test_meas (i : Fin 6) : Measurable (test φ i) :=
  (w.smooth i).continuous.measurable.comp unpack.measurable

omit w in
theorem section_box (A : ℝ) (k : IsCompact D) :
    ∃ W, IsCompact W ∧ sectionSet A D ⊆ W := by
  refine ⟨_,((isCompact_Icc (a:=(0:ℝ)) (b:=A)).prod k).image
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.continuous,fun y hy => ?_⟩
  exact ⟨(y.fst,y.snd),⟨Ioo_subset_Icc_self hy.1,hy.2⟩,rfl⟩

omit w in
theorem section_finite (A : ℝ) (k : IsCompact D) :
    IsFiniteMeasure (volume.restrict (sectionSet A D)) := by
  obtain ⟨W,c,h⟩ := section_box A k
  exact ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono h).trans_lt c.measure_lt_top⟩

/-- The generator acting on the test in forward and adjoint form. -/
def forward (m q : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ) (δ : ℝ)
    (U : Spacetime → Values) (χ : Weight) (i : Fin 6) (y : XP) :=
  drift m q χ i U y - test (jumpWeight rate δ χ) i y

def adjoint (m q : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ) (δ : ℝ)
    (U : Spacetime → Values) (φ : Weight) (i : Fin 6) (y : XP) :=
  drift m q φ i U y + test (jumpWeight rate δ φ) i y

def distanceTo (F : Fin 6 → Spacetime → Space → ℝ) (χ : Weight) (i : Fin 6) (y : XP) :=
  |F i y.1 y.2 - test χ i y|

theorem Local.pair {δ : ℝ} (j : ∀ i, Integrable (fun y =>
    adjoint m q rate δ U φ i y * distanceTo F χ i y)
      (sectionMeasure A D (closedBall 0 R))) :
    pairing A m q rate δ U F φ χ = ∑ i, ∫ y,
      adjoint m q rate δ U φ i y * distanceTo F χ i y ∂sectionMeasure A D (closedBall 0 R) := by
  refine section_integral w.closed.measurableSet measurableSet_closedBall j ?_
  filter_upwards with t
  filter_upwards with x i
  filter_upwards with p hp
  exact mul_eq_zero_of_left (w.dual_zero m q rate δ U t i hp) _

theorem Local.errors_eq {δ : ℝ} (j : ∀ i, Integrable (fun y =>
    test φ i y * |Q i y.1 y.2 - forward m q rate δ U χ i y|)
      (sectionMeasure A D (closedBall 0 R))) :
    errors A m q rate δ U Q φ χ = ∑ i, ∫ y,
      test φ i y * |Q i y.1 y.2 - forward m q rate δ U χ i y|
        ∂sectionMeasure A D (closedBall 0 R) := by
  have e (t : ℝ) (x : Space) (i : Fin 6) (p : Space) :
      |defect m q rate δ U χ t (read Q t) i (x,p)| * φ i (t,x,p) =
      test φ i (WithLp.toLp 2 (t,x),p) *
        |Q i (WithLp.toLp 2 (t,x)) p - forward m q rate δ U χ i (WithLp.toLp 2 (t,x),p)| := by
    rw [mul_comm,forward,sub_sub_eq_add_sub]
    rfl
  unfold errors total
  simp_rw [e]
  refine section_integral w.closed.measurableSet measurableSet_closedBall j ?_
  filter_upwards with t
  filter_upwards with x i
  filter_upwards with p hp
  exact mul_eq_zero_of_left (w.zero i t hp) _

end Comparison

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
