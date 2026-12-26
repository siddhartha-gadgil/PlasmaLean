/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingLoadRiesz
public import PlasmaLean.Design.CircularMovingWorkDerivative
public import PlasmaLean.Design.CircularMovingStrongDerivative

/-! # Strong smoothness of translated Neumann loads -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open CurvedFace

open CoilControl.SmoothBoundary

open scoped ContDiff


open Frequency CoilControl PhaseData


open scoped RealInnerProductSpace

namespace AmbientShift

variable {i j : CurvedFace} {U : Set Space} {F : ℝ → Space → Space}

private theorem work_linear {B : Space → Space} {h : Label}
    (cb : Continuous (B ∘ i.toTestFace.map)) (ch : Continuous h) :
    ∃ f : potentials →ₗ[ℝ] ℝ, ∀ u, f u = shapeWork i B h (gradient u.val) := by
  let g (u : potentials) := fun q => i.area q * h q *
    ⟪gradient u.val (i.toTestFace.map q),B (i.toTestFace.map q)⟫
  have c (u) : Continuous (g u) :=
    ((jac_cont i.toClockFace).mul ch).mul
      ((((gradient_test (test_regularity u).1).1.continuous).comp i.ak.continuous).inner cb)
  refine ⟨{ toFun := fun u => ∫ q, g u q ∂cellMeasure
            map_add' := ?_
            map_smul' := ?_ },fun u => (cell_eq (c u)).symm⟩
  · intro u v
    rw [← integral_add (cell_integrable (c u)) (cell_integrable (c v))]
    apply integral_congr_ae
    filter_upwards with q
    simp only [g,potential_add,Pi.add_apply,inner_add_left,mul_add]
  · intro b u
    rw [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with q
    simp only [g,potential_smul,Pi.smul_apply,real_inner_smul_left]
    ring

/-- One constant per derivative order works for all heights and all nearby times. -/
theorem RegularTangent.load_bounds (r : RegularTangent i F) (weak : WeakCross i j U)
    (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map)) (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ) (h : Label),
      (∀ q, facePoly S a q = (h q : ℂ)) →
      ∀ t ∈ Ioo (-1 : ℝ) 1, ∃ z : gradientSpace U, ‖z‖ ≤ D * Real.sqrt (modeMass S a) ∧
        ∀ u : potentials, ⟪z,testMap U u⟫ = shapeWork i (jet n F t) h (gradient u.val) := by
  obtain ⟨C,pC,bd⟩ := weak.uniform off
  obtain ⟨M,pM,m⟩ := (r.jets n).uniform
  refine ⟨Real.sqrt (C * M^2),by positivity,?_⟩
  intro S a h rep t ht
  have ch : ContDiff ℝ 1 h := by
    simpa only [rep,Complex.ofReal_re] using (facePoly_real_smooth S a (n := 1))
  have c := (r.jets n).slice t
  obtain ⟨f,hf⟩ := work_linear c.continuous ch.continuous
  have p : 0 ≤ modeMass S a :=
    Finset.sum_nonneg fun k _ => mul_nonneg (zero_le_one.trans (Frequency.one_le k 0)) (sq_nonneg _)
  have d := bd _ M c ((r.jets n).tangent t) (m t (Ioo_subset_Icc_self ht)) S a h rep
  suffices b : ∀ u, ‖f u‖ ≤ Real.sqrt (C*M^2) * Real.sqrt (modeMass S a) * ‖testMap U u‖ by
    obtain ⟨z,pz,e⟩ := test_riesz (testMap U) f (by positivity) b
    exact ⟨z,pz,fun u => (e u).trans (hf u)⟩
  intro u
  apply le_of_sq_le_sq _ (by positivity)
  rw [hf,Real.norm_eq_abs,sq_abs,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt p,
    testMap_sq]
  exact d _ (test_regularity u).1 (test_regularity u).2

/-- Riesz representatives are smooth in Hilbert norm, with uniform bounds for
each derivative order at the origin. -/
theorem RegularTangent.smooth_loads (r : RegularTangent i F) (weak : WeakCross i j U)
    (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map)) :
    ∃ D : ℕ → ℝ, (∀ n, 0 ≤ D n) ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ) (h : Label),
      (∀ q, facePoly S a q = (h q : ℂ)) →
      ∃ z : ℝ → gradientSpace U, ContDiffAt ℝ ∞ z 0 ∧
        (∀ n, ‖iteratedDeriv n z 0‖ ≤ D n * Real.sqrt (modeMass S a)) ∧
        ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ u : potentials,
          ⟪z t,testMap U u⟫ = shapeWork i (F t) h (gradient u.val) := by
  choose D pD get using r.load_bounds weak off
  refine ⟨D,pD,?_⟩
  intro S a h rep
  have ch : ContDiff ℝ 1 h := by
    simpa only [rep,Complex.ofReal_re] using (facePoly_real_smooth S a (n := 1))
  choose! v b e using fun n => get n S a h rep
  have bd (n) : ∃ C : ℝ, ∀ t ∈ Ioo (-1 : ℝ) 1, ‖v n t‖ ≤ C :=
    ⟨_,b n⟩
  have d (n : ℕ) (u : potentials) (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (fun z => ⟪v n z,testMap U u⟫) ⟪v (n+1) t,testMap U u⟫ t := by
    rw [e (n+1) t ht u]
    apply (r.work_derivative n ch.continuous (test_regularity u).1 t).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz using e n z hz u
  have h0 : (0:ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨v 0,strong_smooth (testMap_dense U) bd d 0 0 h0,?_,?_⟩
  · intro n
    rw [strong_iterated (testMap_dense U) bd d n]
    exact b n 0 h0
  · intro t ht u
    have z : AmbientShift.jet 0 F t = F t := by
      funext x
      simp [AmbientShift.jet]
    rw [← z]
    exact e 0 t ht u

end AmbientShift

end Persist
end PlasmaLean.Circular.Construction.Flow
