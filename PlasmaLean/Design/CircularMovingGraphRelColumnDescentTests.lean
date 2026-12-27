/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnDescentTransfer
public import PlasmaLean.Design.CircularMovingGraphRelColumnSide
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Tangential symmetry from physical representatives and convergence of momentum tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone
open Kernel.Local.Reaction
namespace Column

variable {T C b L : ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ}

private theorem slice_int (m : ∀ i, Pulse.LimitBox C (g i)) (i : Fin 6) (x : Spacetime) :
    Integrable (g i x) (Average.ν L) := by
  have : IsFiniteMeasure (Average.ν L) := ⟨by simp [Average.ν]; finiteness⟩
  exact Integrable.of_bound (m i).1.of_uncurry_left.aestronglyMeasurable C
    (ae_of_all _ fun p => (Real.norm_of_nonneg ((m i).2 x p).1).trans_le ((m i).2 x p).2)

/-- If all continuous velocity moments converge on the same subsequence,
equality of the corresponding approximate slices implies equality of
the two limit slices, including for the original phase density. -/
theorem tests_equal (m : ∀ i, Pulse.LimitBox C (g i)) {x y : Spacetime}
    (hx : Pulse.TestsAt L F g x) (hy : Pulse.TestsAt L F g y) (i : Fin 6)
    (e : ∀ᶠ n in atTop, F i n x =ᵐ[Average.ν L] F i n y) :
    g i x =ᵐ[Average.ν L] g i y := by
  refine ae_eq_of_integral_contDiff_smul_eq (slice_int m i x).locallyIntegrable
    (slice_int m i y).locallyIntegrable ?_
  intro φ h _
  refine tendsto_nhds_unique_of_eventuallyEq (hx i φ h.continuous) (hy i φ h.continuous) ?_
  filter_upwards [e] with n v
  apply integral_congr_ae
  filter_upwards [v] with p l
  rw [l]

/-- The velocity-averaging subsequence need not depend on the
tangential translation. Eventual symmetry suffices at each time. -/
theorem Symmetric.of_tests (m : ∀ i, Pulse.LimitBox C (g i))
    (w : Pulse.Throughout T L F g)
    (a : ∀ i, ∀ y : Space, ⟪y,axis⟫ = 0 → ‖y‖ ≤ 1 →
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space, x ∈ closedBall (0:Space) b →
        ∀ᶠ n in atTop, F i n (WithLp.toLp 2 (t,x+y)) =ᵐ[Average.ν L]
          F i n (WithLp.toLp 2 (t,x))) : Symmetric T b L g := by
  intro i y q v
  have l := (m i).1
  have k : Measurable (fun u : (ℝ × Space) × Space =>
      g i (WithLp.toLp 2 (u.1.1,u.1.2+y)) u.2) :=
    l.comp (((WithLp.measurable_toLp 2 _).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).add measurable_const))).prodMk measurable_snd)
  have j : Measurable (fun u : (ℝ × Space) × Space =>
      g i (WithLp.toLp 2 u.1) u.2) :=
    l.comp (((WithLp.measurable_toLp 2 _).comp measurable_fst).prodMk measurable_snd)
  let p := fun z : (ℝ × Space) × Space => z.1.2 ∈ closedBall (0:Space) b →
    g i (WithLp.toLp 2 (z.1.1,z.1.2+y)) z.2 = g i (WithLp.toLp 2 z.1) z.2
  have d : MeasurableSet {z | p z} :=
    (measurableSet_closedBall.preimage (measurable_snd.comp measurable_fst)).imp
      (measurableSet_eq_fun k j)
  let e := (MeasurableEquiv.prodAssoc : (ℝ × Space) × Space ≃ᵐ ℝ × Space × Space)
  have c : MeasurableSet {u | p (e.symm u)} := d.preimage e.symm.measurable
  have h : ∀ᵐ u ∂(volume.restrict (Ioc 0 T)).prod (volume.prod (Average.ν L)), p (e.symm u) := by
    apply (Measure.ae_prod_iff_ae_ae c).mpr
    filter_upwards [w,a i y q v] with t z l
    apply (Measure.ae_prod_iff_ae_ae (c.preimage (measurable_const.prodMk measurable_id))).mpr
    filter_upwards [z,(measurePreserving_add_right volume y).quasiMeasurePreserving.ae z,l]
      with x r s d
    by_cases qx : x ∈ closedBall (0:Space) b
    · filter_upwards [tests_equal m s r i (d qx)] with p e _
      exact e
    exact ae_of_all _ fun _ a => (qx a).elim
  exact (measurePreserving_prodAssoc _ _ _).quasiMeasurePreserving.ae h

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
