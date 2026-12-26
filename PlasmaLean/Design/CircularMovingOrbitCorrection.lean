/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitLoad
public import PlasmaLean.Design.CircularMovingGraphOrientation

/-! # Half-order endpoint for the nonlinear weak correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth





open scoped fwdDiff



open scoped ContDiff


open scoped ShapeCoefficient
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : X →ₗ[ℝ] (Space → Space)) {q n : ℕ} {U S L Ω : Set Space} {B : Space → Space}

set_option maxHeartbeats 600000 in
/-- A graph with controlled displacement energy and bounded low-order correction
jets has the sharp half-order orbit bound on the entire domain. -/
theorem correction_half (hL : IsCompact L)
    (sm : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2))
    (fix : ∀ t x, x ∉ L → D t x = 0) (mu : MeasurableSet U)
    (op : IsOpen Ω) (sub : closure U ∩ L ⊆ Ω)
    (cb : ContDiffOn ℝ (↑(n+1 : ℕ)) B Ω)
    (p : n ≤ 2*q) (l : q ≤ n) :
    ∀ᶠ u in 𝓝 (0:X), ContDiff ℝ (q+1) (D u) →
      (∀ x ∈ closure U \ S, ContDiffAt ℝ ∞ (D u) x) →
      ∀ v : gradientSpace U, WeakCorrection D U B u v →
      ∀ P : AmbientShift, (∀ t, P.move t '' U = U) →
      Summable (fun j : ℕ => ((2:ℝ)^j)^(2*n+1) *
        motionEnergy (shiftedMotion P (D u) (n+1) j)) →
      (∀ b ≤ n-q, CollarJet P U S v b) →
      HalfOrbit n (fun t => P.pullGradient U t v) := by
  obtain ⟨A,c,e⟩ := graph_metric D hL sm fix
  have i0 : (compress U A 0).IsInvertible := by
    rw [compress_zero D U e.self_of_nhds]
    exact ⟨ContinuousLinearEquiv.refl ℝ (gradientSpace U),rfl⟩
  filter_upwards [e,(compress_smooth U c).continuousAt.eventually i0.eventually_nhds,
    metric_spatial D hL sm fix q,graph_orientation D hL sm fix]
    with u eu iu reg ou cu away v sol P side energy jets
  have data : MatrixData q (A u) := by
    refine ⟨?_,L,hL,ContinuousLinearMap.id ℝ Space,fun x hx => ?_⟩
    · rw [show ⇑(A u) = metric D u from funext eu]; exact reg cu
    · rw [eu,metric_off D hL fix u x hx]
  obtain ⟨M,K,hK,cM,eq,off⟩ := data.translate P
  have ku : HasCompactSupport (D u) :=
    HasCompactSupport.of_support_subset_isCompact hL
      (fun x hx => by by_contra y; exact hx (fix u x y))
  have em (t x) : M t x = P.shiftMatrix (metric D u) t x := by
    rw [eq,show ⇑(A u) = metric D u from funext eu]
  have fd := CollarData.of_graph P D hK p cu ku energy (fun x => (ou x).1)
    (fun x => (ou x).2) away cM off em
  have load := graphLoad_rates P D hL fix mu side op sub cb p l cu energy
    (fun x => (ou x).1) (fun x => (ou x).2) sol (A := A u) eu eq
  have im : (compress U M 0).IsInvertible := by
    rw [← translated_matrix (P := P) mu side eq,P.translatedOperator_zero mu side]
    exact iu
  apply collar_half P mu side v l (K := ‖(compress U M 0).inverse‖) _ load.1 load.2
    fd.low fd.collar fd.mass fd.top jets
  intro x
  exact (congrArg norm (im.inverse_apply_self x).symm).le.trans
    ((compress U M 0).inverse.le_opNorm _)
