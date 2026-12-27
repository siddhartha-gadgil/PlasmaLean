/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLoadParts
public import PlasmaLean.Design.CircularMovingGraphMovedFrame

/-! # Half-order trace control by the two displaced loads -/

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


namespace Load

variable {i j : CurvedFace} {U V : Plane → Plane}

def Test (i j : CurvedFace) (U : Plane → Plane) (h : Label) (E : ℝ) :=
  ∀ u : Space → ℝ, ContDiff ℝ 2 u → HasCompactSupport u →
    (∀ q, u (j.toTestFace.map q) = 0) →
    functional U h (u ∘ i.toTestFace.map) ^ 2 ≤ E * dirichlet u

theorem test_poly (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map))
    (U : Plane → Plane) {r : Label} (cr : ContDiff ℝ 2 r) (pr : Periodic r) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ) (h : Label) (E : ℝ),
      0 ≤ E → Test i j U h E →
      functional U h (r * (Complex.reCLM ∘ facePoly S a)) ^ 2 ≤ E * (A * modeMass S a) := by
  obtain ⟨A,pA,lift⟩ := i.fourier_lift j.emb.periodicTorus.isCompact_range_torusMap.isClosed off cr pr
  refine ⟨A,pA,?_⟩
  intro S a h E pe test
  obtain ⟨u,cu,ku,zu,eu,bu⟩ := lift S a Complex.reCLM
    (Complex.reCLM.opNorm_le_bound zero_le_one fun z => by simpa using Complex.abs_re_le_norm z)
  rw [← show u ∘ i.toTestFace.map = r * (Complex.reCLM ∘ facePoly S a) from funext eu]
  exact (test u cu ku fun q => zu _ (mem_range_self q)).trans
    (mul_le_mul_of_nonneg_left bu pe)

def Bounded (i j : CurvedFace) (U V : Plane → Plane) (h : Label) (E : ℝ) :=
  weightedRow i h h ≤ E ∧ Test i j U h E ∧ Test i j V h E

theorem bound_direction (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map))
    (frame : GraphMetric.MovedFrame U V) {d : Plane} (hd : d = (1,0) ∨ d = (0,1)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ) (h : Label) (E : ℝ),
      ContDiff ℝ 1 h → Periodic h → Bounded i j U V h E →
      angularTest h (Complex.reCLM ∘ facePoly S a) d ^ 2 ≤ A * E * modeMass S a := by
  obtain ⟨r,s,cr,pr,cs,ps,inv⟩ := frame.inv d
  obtain ⟨A,pa,one⟩ := test_poly off U cr pr
  obtain ⟨B,pb,two⟩ := test_poly off V cs ps
  have cr' : ContDiff ℝ 1 r := cr.of_le (by norm_num)
  have cs' : ContDiff ℝ 1 s := cs.of_le (by norm_num)
  have cb := rest_cont i cr' cs' frame.cu frame.cv
  obtain ⟨C,pc,three⟩ := fourier_mass i cb
  refine ⟨3*(A+B+C),by positivity,?_⟩
  intro S a h E ch ph test
  have pe := (weightedRow_nonneg i h).trans test.1
  have x := one S a h E pe test.2.1
  have y := two S a h E pe test.2.2
  let w := Complex.reCLM ∘ facePoly S a
  have cw : ContDiff ℝ 1 w := facePoly_real_smooth S a
  have pw : Periodic w := facePoly_real_periodic S a
  have z := (weightedRow_cauchy i ch.continuous (cw.continuous.mul cb)).trans
    (mul_le_mul test.1 (three S a Complex.reCLM (Complex.reCLM.opNorm_le_bound
      zero_le_one fun z => by simpa using Complex.abs_re_le_norm z))
      (weightedRow_nonneg i _) pe)
  have e := load_identity i cr' cs' frame.cu frame.cv ch.continuous cw inv
  rw [test_parts ch ph cw pw d hd,neg_sq,eq_sub_of_add_eq' (show
    weightedRow i h (w * rest i r s U V) + angularTest w h d =
      functional U h (r*w) + functional V h (s*w) by rw [add_comm,e])]
  unfold w at z ⊢
  generalize functional U h (r * (Complex.reCLM ∘ facePoly S a)) = X at x ⊢
  generalize functional V h (s * (Complex.reCLM ∘ facePoly S a)) = Y at y ⊢
  generalize weightedRow i h ((Complex.reCLM ∘ facePoly S a) * rest i r s U V) = Z at z ⊢
  nlinarith only [x,y,z,sq_nonneg (X-Y),sq_nonneg (X+Z),sq_nonneg (Y+Z)]

theorem poly_bound (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map))
    (frame : GraphMetric.MovedFrame U V) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ) (h : Label) (E : ℝ),
      (∀ q, facePoly S a q = (h q : ℂ)) → Bounded i j U V h E → modeMass S a ≤ C * E := by
  obtain ⟨A,pA,mass⟩ := i.poly_mass
  have dir (d : Plane) (hd : d = (1,0) ∨ d = (0,1)) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ) (h : Label) (E : ℝ),
        ContDiff ℝ 1 h → Periodic h → Bounded i j U V h E →
        angularTest h (Complex.reCLM ∘ facePoly S a) d = (2*π)^2 * modeMass S a →
        modeMass S a ≤ C * E := by
    obtain ⟨C,pc,go⟩ := bound_direction off frame hd
    refine ⟨C / ((2*π)^2)^2,by positivity,?_⟩
    intro S a h E ch ph test ev
    have t := go S a h E ch ph test
    rw [ev,mul_pow] at t
    have p : 0 ≤ modeMass S a :=
      Finset.sum_nonneg fun k _ => mul_nonneg (zero_le_one.trans (one_le k 0)) (sq_nonneg _)
    rcases p.eq_or_lt with zero|pos
    · rw [← zero]
      exact mul_nonneg (by positivity) ((weightedRow_nonneg i h).trans test.1)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ pos
    linarith only [t]
  obtain ⟨B,pB,first⟩ := dir (1,0) (.inl rfl)
  obtain ⟨D,pD,second⟩ := dir (0,1) (.inr rfl)
  refine ⟨3*(A / (2*π)^2 + B + D)+1,by positivity,?_⟩
  intro S a h E real test
  have ch : ContDiff ℝ 1 h := by
    simpa only [real,Complex.ofReal_re] using (facePoly_real_smooth S a (n := 1))
  have ph : Periodic h := by
    simpa only [real,Complex.ofReal_re] using facePoly_real_periodic S a
  have x := first S (dualMode a Prod.fst) h E ch ph test
    (by rw [dual_mode_mass,polynomial_test_fst S a real])
  have y := second S (dualMode a Prod.snd) h E ch ph test
    (by rw [dual_mode_mass,polynomial_test_snd S a real])
  have z : (∑ k ∈ S, ‖a k‖^2) ≤ A / (2*π)^2 * E := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact (mass S a h real).trans (mul_le_mul_of_nonneg_left test.1 pA)
  linarith only [split_mass S a,x,y,z,(weightedRow_nonneg i h).trans test.1]

end Load
end Persist
end PlasmaLean.Circular.Construction.Flow
