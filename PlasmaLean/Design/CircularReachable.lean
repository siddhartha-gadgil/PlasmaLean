/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureRegularity

/-! # Periodic selections of limiting differentials -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
variable {c C D r ε : ℝ} {q : ℝ × ℝ}

variable {R : ℝ} {L : NNReal} {P : ℝ × ℝ →L[ℝ] ℝ}

theorem Reachable.shift (h : Reachable F q P) (a : ℝ × ℝ) (m : ℝ)
    (e : ∀ z, F (z+a) = F z + m) : Reachable F (q+a) P := by
  obtain ⟨x,dx,tx,dp⟩ := h
  refine ⟨fun n => x n+a,?_,tx.add_const a,?_⟩
  · intro n
    rw [← differentiableAt_comp_add_right,funext e]
    exact (dx n).add_const _
  simp only [← fderiv_comp_add_right (f := F) a,funext e,fderiv_add_const]
  exact dp

theorem reachable_periodic (lf : LipschitzWith L F) {m : ℝ}
    (fx : ∀ x u, F (x+2*π,u) = F (x,u)) (ft : ∀ x u, F (x,u+2*π) = F (x,u)+m) :
    ∃ J : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ), (∀ q, Reachable F q (J q)) ∧
      (∀ x u, J (x+2*π,u) = J (x,u)) ∧ (∀ x u, J (x,u+2*π) = J (x,u)) := by
  classical
  let J := fun q => Classical.choose (reachable_exists lf q)
  have shift (a : ℝ × ℝ) (b : ℝ) (e : ∀ z, F (z+a) = F z+b) (q : ℝ × ℝ) : J (q+a) = J q := by
    have eq : Reachable F (q+a) = Reachable F q := by
      funext P
      apply propext
      refine ⟨fun h => ?_,fun h => h.shift a b e⟩
      have back (z) : F (z+ -a) = F z + -b := by
        have d := e (z+ -a)
        rw [neg_add_cancel_right] at d
        linarith
      simpa using h.shift (-a) (-b) back
    unfold J
    congr 1
  refine ⟨J,fun q => Classical.choose_spec (reachable_exists lf q),?_,?_⟩
  · intro x u
    simpa using shift (2*π,0) 0 (by rintro ⟨x,u⟩; simp [fx]) (x,u)
  intro x u
  simpa using shift (0,2*π) m (by rintro ⟨x,u⟩; simp [ft]) (x,u)

theorem Reachable.eq_fderiv (r : Reachable F q P) (h : SecondBound F D R)
    (pd : 0 < D) (pr : 0 < R) (lf : LipschitzWith L F) (df : DifferentiableAt ℝ F q) :
    P = fderiv ℝ F q := by
  obtain ⟨G,d,e,b⟩ := r.support h pd pr lf
  have mx : IsLocalMax (fun z => F z + G z) q :=
    Eventually.of_forall fun z => by
      change F z + G z ≤ F q + G q
      linarith [b z]
  have eq := mx.hasFDerivAt_eq_zero (df.hasFDerivAt.add d)
  exact (sub_eq_zero.mp (by rwa [sub_eq_add_neg] : fderiv ℝ F q - P = 0)).symm

end PlasmaLean.Circular.Construction.Flow
