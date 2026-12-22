/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingControlledNear

/-! # A fixed range of real and complex metric coefficients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl

open MetricData.RealBounds

open MetricSheet

private theorem common_control {W : Set ℝ} {l : ℝ} {F : ℝ → Angular}
    (h : SweepLip W (Newton.strip l) F) :
    ∃ M : ℝ, ∀ N : ℝ, M ≤ N → CoeffControl W l N F := by
  obtain ⟨M,_,bd,lip⟩ := h
  refine ⟨M,fun N mn => ⟨fun x hx z hz => (bd x hx z hz).trans mn,?_⟩⟩
  intro x hx y hy z hz
  exact (lip x hx y hy z hz).trans (mul_le_mul_of_nonneg_right mn (abs_nonneg _))

theorem control_exists {W : Set ℝ} {g : ℝ → MetricData} {J : ℝ → Label} {l : ℝ}
    (h : PeriodicData W g J l) (pl : 0 < l) (ne : W.Nonempty) :
    ∃ s N : ℝ, 0 < s ∧ 1 ≤ N ∧ ControlledData W g J s N := by
  obtain ⟨_,_⟩ := ne
  obtain ⟨a,ha⟩ := common_control h.1.1
  obtain ⟨b,hb⟩ := common_control h.1.2.1
  obtain ⟨c,hc⟩ := common_control h.1.2.2.1
  obtain ⟨e,he⟩ := common_control h.1.2.2.2
  obtain ⟨p,hp⟩ := common_control h.2.1
  obtain ⟨q,hq⟩ := common_control h.2.2.1
  let N := max 1 (max a (max b (max c (max e (max p q)))))
  have lim : 1 ≤ N ∧ a ≤ N ∧ b ≤ N ∧ c ≤ N ∧ e ≤ N ∧ p ≤ N ∧ q ≤ N := by
    simp only [← max_le_iff]
    exact le_rfl
  obtain ⟨pn,ma,mb,mc,me,mp,mq⟩ := lim
  exact ⟨l,N,pl,pn,h,ha N ma,hb N mb,hc N mc,he N me,hp N mp,hq N mq⟩

end PlasmaLean.Circular.Construction.Flow
