/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTwinHalf
public import PlasmaLean.Design.CircularWallTwinScale
public import PlasmaLean.Design.CircularWallTwinLimit

/-! # Inner spectral control with test-dependent loss at the neighboring face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

namespace ClockFace

theorem twin_gap (i : ClockFace) {C ε : ℝ} (pc : 0 < C) (pe : 0 < ε) :
    ∃ (S : Finset FaceMode) (η : ℝ), 0 < η ∧
    ∀ (B s h r : ℝ) (b : Loss), 0 < B → 0 < s → 0 < h → 0 < r →
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
    ∀ (T : FaceTest) (E D a : ℝ), 0 ≤ E → 0 ≤ a → a ≤ δ*E →
      i.Twin T C B E D s h r a b → i.Low T (η*E) S →
      D ≤ ε*E ∧ halfCost (i.modes T) ≤ K*E := by
  obtain ⟨S,η,pη,exclude⟩ := i.exclude_unit pc pe
  refine ⟨S,η,pη,?_⟩
  intro B s h r b pb ps ph pr
  have small : ∃ δ : ℝ, 0 < δ ∧ ∀ (T : FaceTest) (a : ℝ), 0 ≤ a → a ≤ δ →
      i.Twin T C B ε⁻¹ 1 s h r a b → i.Low T (η*ε⁻¹) S → False := by
    by_contra! bad
    choose T a pa ub tests low using fun n : ℕ => bad (1/((n:ℝ)+1)) (by positivity)
    have lim := squeeze_zero pa ub tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨U,data,l⟩ := i.twin_limit pc (by positivity) ps ph pr lim T tests (fun n => (low n).1)
    exact exclude U r pr data l
  obtain ⟨δ,pδ,block⟩ := small
  obtain ⟨J,pj,spec⟩ := i.spectral (show 0 < max C B from pc.trans_le (le_max_left _ _))
  refine ⟨δ*ε,ε+2*J*(1+ε),by positivity,by positivity,?_⟩
  intro T E D a en an ae t low
  have bound : D ≤ ε*E := by
    by_contra! bad
    have pd := (mul_nonneg pe.le en).trans_lt bad
    have ed : E/D ≤ ε⁻¹ := by
      rw [div_le_iff₀ pd,← div_eq_inv_mul,le_div_iff₀ pe,mul_comm]
      exact bad.le
    obtain ⟨U,test,l⟩ := t.scale low pd
    have ad : a/D ≤ δ := by
      rw [div_le_iff₀ pd]
      rw [mul_assoc] at ae
      exact ae.trans (mul_le_mul_of_nonneg_left bad.le pδ.le)
    apply block U (a/D) (by positivity) ad (test.raise pc pb ps ph pr ed)
    exact low_mono l (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left ed pη.le)
  have dn : 0 ≤ D := t.mass.tsum_eq ▸ tsum_nonneg (fun k => sq_nonneg ‖i.modes T k‖)
  have tests := spec T E D 0 h _ S en dn le_rfl ph (t.coarse ps ph en) low
  rw [zero_div,add_zero] at tests
  obtain ⟨_,x,y,_⟩ := tests
  refine ⟨bound,(t.half en pj x y).trans ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left bound pj.le]

end ClockFace

end Persist

end PlasmaLean.Circular.Construction.Flow
