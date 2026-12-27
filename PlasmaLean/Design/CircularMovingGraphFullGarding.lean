/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLoadSmooth

/-! # A Gårding estimate with explicit finite-mode remainder -/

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

private theorem partial_garding (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map))
    (frame : GraphMetric.MovedFrame U V) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset FaceMode) (h : Label) (E : ℝ),
      ContDiff ℝ 1 h → Periodic h →
      Bounded i j U V h E → modeMass S (loadCoeff h) ≤ C * E + 3 * traceMass h := by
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
  refine ⟨3*(B+D)+1,by positivity,?_⟩
  intro S h E ch ph test
  have x := first S (dualMode (loadCoeff h) Prod.fst) h E ch ph test
    (by rw [dual_mode_mass,partial_test_fst S ch ph])
  have y := second S (dualMode (loadCoeff h) Prod.snd) h E ch ph test
    (by rw [dual_mode_mass,partial_test_snd S ch ph])
  have z : (∑ k ∈ S, ‖loadCoeff h k‖^2) ≤ traceMass h := by
    have sm := trace_sum ch.continuous
    rw [← sm.tsum_eq]
    exact sm.summable.sum_le_tsum S (fun k _ => sq_nonneg _)
  linarith only [split_mass S (loadCoeff h),x,y,z,(weightedRow_nonneg i h).trans test.1]

private theorem absorb_low {h : Label} (ch : Continuous h) {C D E : ℝ}
    {L : Finset FaceMode} (band : ∀ k, R k 0 < 2*D → k ∈ L)
    (bd : ∀ S, modeMass S (loadCoeff h) ≤ C * E + D*traceMass h) :
    ∀ S, modeMass S (loadCoeff h) ≤ 2*C * E + 2*D * ∑ k ∈ L, ‖loadCoeff h k‖^2 := by
  have small : 2*D * traceMass h ≤ C * E + D*traceMass h + 2*D * ∑ k ∈ L, ‖loadCoeff h k‖^2 := by
    apply le_of_tendsto ((trace_sum ch).mul_left (2*D))
    filter_upwards [eventually_ge_atTop L] with S hs
    change (∑ k ∈ S, 2*D * ‖loadCoeff h k‖^2) ≤ _
    rw [← Finset.sum_sdiff hs,Finset.mul_sum]
    refine add_le_add_left ?_ _
    refine le_trans ?_ (bd (S \ L))
    apply Finset.sum_le_sum
    intro k hk
    have hi := (Finset.mem_sdiff.mp hk).2
    exact mul_le_mul_of_nonneg_right (le_of_not_gt fun lt => hi (band k lt)) (sq_nonneg _)
  intro S
  linarith only [small,bd S]

theorem full_garding (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map))
    (frame : GraphMetric.MovedFrame U V) {J : Label} (cj : Continuous J) :
    ∃ (L : Finset FaceMode) (C D : ℝ), 0 < C ∧ 0 < D ∧
      ∀ (S : Finset FaceMode) (h : Label) (E : ℝ), ContDiff ℝ 1 h → Periodic h →
      0 ≤ E → Test i j U h E → Test i j V h E →
      modeMass S (loadCoeff h) ≤ C * (E + potential J h) + D * ∑ k ∈ L, ‖loadCoeff h k‖^2 := by
  obtain ⟨C,pc,est⟩ := partial_garding off frame
  obtain ⟨D,pd,sh⟩ := full_shift i cj
  obtain ⟨L,band⟩ := load_band (2*(C*D+3))
  refine ⟨L,2*C,2*(C*D+3),by positivity,by positivity,?_⟩
  intro S h E ch ph pe tx ty
  have m := weightedRow_nonneg i h
  have up : ∀ W, Test i j W h E → Test i j W h (E + weightedRow i h h) := by
    intro W test u cu ku zu
    exact (test u cu ku zu).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right m) (integral_nonneg fun _ => sq_nonneg _))
  refine absorb_low ch.continuous band ?_ S
  intro T
  apply (est T h _ ch ph ⟨le_add_of_nonneg_left pe,up _ tx,up _ ty⟩).trans
  linarith only [mul_le_mul_of_nonneg_left (sh h ch.continuous) pc.le]

open GraphMetric
variable {Ψ : Space ≃ₜ Space} {D : Set Space} {Y : Space → Space}
  {i j : CurvedFace} {U V : Plane → Plane} {K M A B : Plane → Space}

theorem side_garding (reg : RegularMove Ψ) {R : ℝ}
    (fix : EqOn Ψ id (ball (0 : Space) R)ᶜ)
    (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map))
    (mi : ∀ q, Ψ (i.toTestFace.map q) = K q)
    (mj : ∀ q, Ψ (j.toTestFace.map q) = M q)
    (ck : ContDiff ℝ 1 K) (fr : FluxFrame K A B) {J : Label} (cj : Continuous J) :
    ∃ (L : Finset FaceMode) (C D : ℝ), 0 < C ∧ 0 < D ∧
      ∀ (S : Finset FaceMode) (h : Label),
      ContDiff ℝ 1 h → Periodic h →
      ∀ {P Q : Set Space} {X Y : Space → Space}, MeasurableSet P → MeasurableSet Q →
      Side K M A h (Ψ '' P) X → Side K M B h (Ψ '' Q) Y →
      modeMass S (loadCoeff h) ≤ C * ((energy (Ψ '' P) X + energy (Ψ '' Q) Y)/2 + potential J h) +
        D * ∑ k ∈ L, ‖loadCoeff h k‖^2 := by
  obtain ⟨P,pp,b⟩ := finite_distortion reg fix
  obtain ⟨U,V,frame,one,two⟩ := fr
  obtain ⟨L,C,G,pc,pg,go⟩ := full_garding off frame
    (show Continuous (fun q => (2*P) * J q) from continuous_const.mul cj)
  refine ⟨L,C*(2*P),G,by positivity,pg,?_⟩
  intro S h ch ph D E X Y md me sx sy
  have x := side_test reg mi mj ck one b md sx
  have y := side_test reg mi mj ck two b me sy
  have en (D : Set Space) (X : Space → Space) : 0 ≤ energy D X :=
    integral_nonneg fun _ => sq_nonneg _
  have mono {W : Plane → Plane} {u v : ℝ} (t : Test i j W h u) (le : u ≤ v) :
      Test i j W h v := fun f c k m => (t f c k m).trans
        (mul_le_mul_of_nonneg_right le (integral_nonneg fun _ => sq_nonneg _))
  have l := go S h _ ch ph (mul_nonneg pp.le (add_nonneg (en (Ψ '' D) X) (en (Ψ '' E) Y)))
    (mono x (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (en _ _)) pp.le))
    (mono y (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (en _ _)) pp.le))
  have e : potential (fun q => 2*P * J q) h = (2*P)*potential J h := by
    unfold potential
    simp_rw [mul_assoc (2*P),integral_const_mul]
  rw [e] at l
  exact l.trans (le_of_eq (by ring))

end Load
end Persist
end PlasmaLean.Circular.Construction.Flow
