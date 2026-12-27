/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphActiveKernel
public import PlasmaLean.Design.CircularMovingGraphCompletionTrace

/-! # Normal Fourier heights on the active energy space -/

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

variable (v : TraceVacuum l j A B D E) (H : Space → Space) (N M : Map3)
  (hc : ContinuousOn H K) {Q : QuadraticForm ℝ (motions v H N M hc)}
  {c : ℝ} (s : ShiftCompletion (Dilation.kineticMap v H N M hc 1) Q c)

/-- Both normal heights are continuous observables on the active space.
Projection of classical motions preserves every Fourier coefficient. -/
def ActiveHeights (C : ℝ) : Prop :=
  ∃ a b : FaceMode → Active.Domain s.j →L[ℝ] ℂ,
    (∀ u k, a k (Active.project s.j (s.i u)) = loadCoeff u.val.1 k) ∧
    (∀ u k, b k (Active.project s.j (s.i u)) = loadCoeff u.val.2.1 k) ∧
    ∀ x : Active.Domain s.j, ∀ S T : Finset FaceMode,
      modeMass S (fun k => a k x) + modeMass T (fun k => b k x) ≤ C * ‖x‖^2

/-- Infinitesimal control on finite sets eliminates the kinetic kernel
without changing the joint bound on Fourier truncations. -/
theorem active_heights {C : ℝ} (pc : 0 < C)
    (bd : ∀ u : motions v H N M hc, ∀ S T : Finset FaceMode,
      modeMass S (loadCoeff u.val.1) + modeMass T (loadCoeff u.val.2.1) ≤ C * ‖s.i u‖^2)
    (small : ∀ L : Finset FaceMode, ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 ≤ D ∧
      ∀ u : motions v H N M hc,
        (∑ r ∈ L, (‖loadCoeff u.val.1 r‖^2 + ‖loadCoeff u.val.2.1 r‖^2)) ≤
          ε * ‖s.i u‖^2 + D * ‖Dilation.kineticMap v H N M hc 1 u‖^2) :
    ActiveHeights v H N M hc s C := by
  obtain ⟨a,b,ha,hb,bound⟩ := completion_trace v H N M hc s pc bd
  refine ⟨fun k => (a k).comp (Active.Domain s.j).subtypeL,
    fun k => (b k).comp (Active.Domain s.j).subtypeL,?_,?_,fun x => bound x.val⟩
  · intro u k
    refine (Active.project_eq s (a k) ?_ u).trans (ha u k)
    intro ε pe
    obtain ⟨D,p,h⟩ := small {k} ε pe
    refine ⟨D,p,fun w => ?_⟩
    have e := h w
    rw [Finset.sum_singleton] at e
    rw [ha]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans e
  · intro u k
    refine (Active.project_eq s (b k) ?_ u).trans (hb u k)
    intro ε pe
    obtain ⟨D,p,h⟩ := small {k} ε pe
    refine ⟨D,p,fun w => ?_⟩
    have e := h w
    rw [Finset.sum_singleton] at e
    rw [hb]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans e

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
