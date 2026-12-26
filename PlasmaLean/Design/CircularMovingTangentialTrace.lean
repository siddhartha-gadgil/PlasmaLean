/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingAtomTrace
public import PlasmaLean.Design.CircularMovingLoadRiesz

/-! # Negative half-order tangential traces for finite-energy gradients -/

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

namespace Frequency

variable {i j : CurvedFace} {U : Set Space} {B : Space → Space}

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

/-- A tangential scalar trace represented in signed real modes, with the
dual half-order energy estimate. -/
structure TangentialTrace (U : Set Space) (r : potentials → Label) where
  coeff : FaceMode → gradientSpace U →L[ℝ] ℝ
  test : ∀ k u, coeff k (testMap U u) = realLoad (r u) k
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : gradientSpace U) (S : Finset FaceMode),
    (∑ k ∈ S, (coeff k v)^2 / R k 0) ≤ C * ‖v‖^2

private theorem half_positive (k : FaceMode) : 0 < R k 0 := zero_lt_one.trans_le (one_le k 0)

theorem TangentialTrace.summable {r : potentials → Label} (T : TangentialTrace U r)
    (v : gradientSpace U) : Summable (fun k => (T.coeff k v)^2 / R k 0) := by
  obtain ⟨C,_,b⟩ := T.bound
  exact summable_of_sum_le (fun k => div_nonneg (sq_nonneg _) (half_positive k).le) (b v)

private theorem half_dual (f : FaceMode → ℝ) {M : ℝ} (p : 0 ≤ M)
    (b : ∀ (S : Finset FaceMode), (∀ k ∈ S, -k ∈ S) → ∀ z : FaceMode → ℝ,
      (∑ k ∈ S, z k * f k)^2 ≤ (∑ k ∈ S, R k 0 * z k ^ 2) * M)
    (S : Finset FaceMode) : (∑ k ∈ S, (f k)^2 / R k 0) ≤ M := by
  let A := S ∪ S.image Neg.neg
  have sym : ∀ k ∈ A, -k ∈ A := by
    intro k hk
    simp only [A,Finset.mem_union,Finset.mem_image] at *
    rcases hk with h | ⟨l,hl,rfl⟩
    · exact Or.inr ⟨_,h,rfl⟩
    exact Or.inl (by simpa)
  have step := b A sym (fun k => f k / R k 0)
  have e (k) : R k 0 * (f k / R k 0)^2 = (f k)^2 / R k 0 := by
    have h := half_positive k
    field_simp
  simp_rw [e,div_mul_eq_mul_div,← sq] at step
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left (s₂ := S.image Neg.neg))
    (fun k _ _ => div_nonneg (sq_nonneg _) (half_positive k).le)).trans ?_
  change (∑ k ∈ A, (f k)^2 / R k 0) ≤ M
  by_contra! bad
  rw [sq] at step
  exact (not_lt_of_ge step) (mul_lt_mul_of_pos_left bad (p.trans_lt bad))

/-- The curl estimate on dense gradient tests extends to a bounded
tangential trace in H⁻¹/². No pointwise values of an L² field are used. -/
theorem trace_of_cross (weak : WeakCross i j U)
    (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map))
    (cb : ContDiff ℝ 2 (B ∘ i.toTestFace.map))
    (tan : ∀ q, ⟪B (i.toTestFace.map q),i.N q⟫ = 0) :
    Nonempty (TangentialTrace U (fun u q => i.area q *
      ⟪gradient u.val (i.toTestFace.map q),B (i.toTestFace.map q)⟫)) := by
  let r (u : potentials) (q : Plane) := i.area q *
      ⟪gradient u.val (i.toTestFace.map q),B (i.toTestFace.map q)⟫
  have cr (u) : Continuous (r u) :=
    (jac_cont i.toClockFace).mul (((gradient_test (test_regularity u).1).1.continuous.comp
      i.ak.continuous).inner cb.continuous)
  have work (S : Finset FaceMode) (sym : ∀ k ∈ S, -k ∈ S) (z : FaceMode → ℝ) (u : potentials) :
      shapeWork i B (realPoly S z) (gradient u.val) = ∑ k ∈ S, z k * realLoad (r u) k := by
    rw [← realLoad_cell sym z (cr u),shapeWork]
    congr 1
    funext q
    unfold r
    ring
  obtain ⟨C,pc,bd⟩ := weak.work off cb tan
  have est (u : potentials) (S : Finset FaceMode) (sym : ∀ k ∈ S, -k ∈ S) (z : FaceMode → ℝ) :
      (∑ k ∈ S, z k * realLoad (r u) k)^2 ≤
      (∑ k ∈ S, R k 0 * z k ^ 2) * (C * ‖testMap U u‖^2) := by
    have a := bd S _ _ (realPoly_eq sym z) _ (test_regularity u).1 (test_regularity u).2
    rw [work S sym,real_modeMass sym,← testMap_sq U] at a
    exact a.trans_eq (by ring)
  have get (k : FaceMode) : ∃ T : gradientSpace U →L[ℝ] ℝ,
      ∀ u, T (testMap U u) = realLoad (r u) k := by
    obtain ⟨n,hn⟩ := mem_square k
    let z : FaceMode → ℝ := Pi.single k 1
    have ch : Continuous (realPoly (square n) z) :=
      Complex.continuous_re.comp (facePoly_cont _ _)
    obtain ⟨f,hf⟩ := work_linear cb.continuous ch
    have e (u) : f u = realLoad (r u) k := by
      rw [hf,work _ (square_symm n),Finset.sum_eq_single_of_mem k hn]
      · simp [z]
      intro l _ ne
      simp [z,ne]
    let M := ∑ l ∈ square n, R l 0 * z l ^ 2
    have p : 0 ≤ M := Finset.sum_nonneg fun l _ => mul_nonneg (half_positive l).le (sq_nonneg _)
    have b (u) : ‖f u‖ ≤ √(M*C) * ‖testMap U u‖ := by
      have a := est u _ (square_symm n) z
      rw [← work _ (square_symm n),← hf] at a
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (by positivity),mul_assoc]
      exact a
    obtain ⟨w,_,h⟩ := test_riesz (testMap U) f (Real.sqrt_nonneg _) b
    exact ⟨innerSL ℝ w,fun u => (h u).trans (e u)⟩
  choose T h using get
  refine ⟨⟨T,h,C,pc,?_⟩⟩
  intro v S
  apply (testMap_dense U).induction_on
    (p := fun w => (∑ k ∈ S, (T k w)^2 / R k 0) ≤ C * ‖w‖^2) v
  · apply isClosed_le <;> fun_prop
  intro u
  simp_rw [h]
  exact half_dual _ (by positivity) (est u) S

end Frequency
end Persist
end PlasmaLean.Circular.Construction.Flow
