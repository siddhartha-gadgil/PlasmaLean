/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphActivePulse

/-! # Simultaneous control of both interfaces on a dilated pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open MeasureTheory PhaseData Frequency CoilControl CoilControl.SmoothBoundary Metric Stress

variable {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E : Map3} {l : ℝ}


open Persist.GraphMetric.Dilation


variable (v : TraceVacuum l j A B D E) (H : Space → Space) (N M : Map3)
  (μ p q : ℝ) (hc : ContinuousOn H K)

def PulseControl : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ τ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
    ∀ γ : ℝ, 0 ≤ γ → ∃ Q : QuadraticForm ℝ (motions v H N M hc),
    (∀ u, Q u = action v H N M μ γ p q u.val) ∧
    ∃ s : ShiftCompletion (kineticMap v H N M hc 1) Q c, Active.Pulse s ∧
      ∃ a b : FaceMode → Active.Domain s.j →L[ℝ] ℂ,
      (∀ u k, a k (Active.project s.j (s.i u)) = loadCoeff u.val.1 k) ∧
      (∀ u k, b k (Active.project s.j (s.i u)) = loadCoeff u.val.2.1 k) ∧
      ∀ L : ℝ, 0 < L → ∀ x y u w,
        EnergyWave.ScaledSolution (Active.embed s.j) c L x y u w →
        ‖x‖^2 + L^2 * ‖y‖^2 < η → ∀ t ∈ Icc 0 (L*τ),
          ‖u t‖^2 + L^2 * ‖w t‖^2 < δ ∧
          ∀ S T, modeMass S (fun k => a k (u t)) + modeMass T (fun k => b k (u t)) < δ

theorem WeakEvolution.pulse (h : WeakEvolution v H N M μ p q hc) :
    PulseControl v H N M μ p q hc := by
  obtain ⟨c,C,pc,pC,h⟩ := h
  refine ⟨c,pc,?_⟩
  intro τ δ pd
  let R := Real.exp (2*|c| * τ)
  have pr : 0 < R := Real.exp_pos _
  refine ⟨δ / (C+1) / R,by positivity,?_⟩
  intro γ pg
  obtain ⟨Q,e,s,d,_,a,b,i,j,bound⟩ := h γ pg
  have pulse := Active.pulse s d
  refine ⟨Q,e,s,pulse,a,b,i,j,?_⟩
  intro L pl x y u w sol small t ht
  obtain ⟨f,g,_,_,growth,uniq⟩ := pulse L pl x y
  obtain ⟨eu,ew⟩ := uniq u w sol
  have h := growth τ t ht
  rw [eu ht.1,ew ht.1] at h
  have z := h.trans_lt (show R * (‖x‖^2 + L^2 * ‖y‖^2) < δ / (C+1) by
    rw [mul_comm]; exact (lt_div_iff₀ pr).mp small)
  have z' := (lt_div_iff₀ (by positivity : 0 < C+1)).mp z
  have k := mul_nonneg (sq_nonneg L) (sq_nonneg ‖w t‖)
  constructor
  · linarith only [z',mul_nonneg pC.le (add_nonneg (sq_nonneg ‖u t‖) k)]
  intro S T
  refine (bound (u t) S T).trans_lt ?_
  linarith only [z',k,mul_nonneg pC.le k,sq_nonneg ‖u t‖]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
