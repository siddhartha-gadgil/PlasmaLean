/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLiftPhase
public import PlasmaLean.Design.CircularMovingGraphLiftStokes
public import PlasmaLean.Design.CircularMovingGraphAdmissible

/-! # Interpolation of finitely many low normal modes by bulk energies -/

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

private theorem en_pos (D : Set Space) (B : Space → Space) : 0 ≤ Load.energy D B :=
  integral_nonneg fun _ => sq_nonneg _

/-- Each mode can have an arbitrarily small coefficient on the frozen variation. -/
theorem PhaseTests.low {T N : Map3} {B : Space → Space} {D : Set Space}
    (ph : PhaseTests T B) (tc : TraceControl T N B D)
    (L : Finset FaceMode) (ε : ℝ) (pe : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Space → Space) (h : Label), ContDiff ℝ 1 V →
      Continuous h → (∀ q, ⟪V (T q),N q⟫ = h q) →
      (∑ r ∈ L, ‖loadCoeff h r‖^2) ≤
        ε * Load.energy D (frozen V B) + C * Load.energy D V := by
  induction L using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨0,le_rfl,fun V h _ _ _ => ?_⟩
    rw [Finset.sum_empty,zero_mul,add_zero]
    exact mul_nonneg pe.le (en_pos _ _)
  | @insert r L hr ih =>
    obtain ⟨c,s,cc,pc,cs,ps,eq⟩ := ph r
    obtain ⟨C,cp,bc⟩ := tc c cc pc _ (half_pos (half_pos pe))
    obtain ⟨S,sp,bs⟩ := tc s cs ps _ (half_pos (half_pos pe))
    obtain ⟨A,ap,ba⟩ := ih _ (half_pos pe)
    refine ⟨C+S+A, by positivity, ?_⟩
    intro V h cv ch n
    rw [Finset.sum_insert hr,eq h ch]
    exact (add_le_add (add_le_add (bc V h cv n) (bs V h cv n)) (ba V h cv ch n)).trans
      (le_of_eq (by ring))

/-- Simultaneous interpolation on the core and shell with a single mass coefficient. -/
theorem phase_low {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E N M : Map3}
    {l : ℝ} {H : Space → Space} (v : TraceVacuum l j A B D E)
    (fr : FluxFrame (torusMap v.R v.z) (v.F ∘ torusMap v.R v.z) (v.G ∘ torusMap v.R v.z))
    (gr : FluxFrame (torusMap v.S v.w) (v.G ∘ torusMap v.S v.w)
      ((H+v.correction.Y) ∘ torusMap v.S v.w))
    (ti : TraceControl (torusMap v.R v.z) N v.F (core v.R v.z))
    (to' : TraceControl (torusMap v.S v.w) M v.G (core v.S v.w \ core v.R v.z))
    (L : Finset FaceMode) (ε : ℝ) (pe : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : MotionData, Admissible v H N M u →
      (∑ r ∈ L, (‖loadCoeff u.1 r‖^2 + ‖loadCoeff u.2.1 r‖^2)) ≤
        ε * (Load.energy (core v.R v.z) (frozen u.2.2.1 v.F) +
          Load.energy (core v.S v.w \ core v.R v.z) (frozen u.2.2.2.1 v.G)) +
        C * (Load.energy (core v.R v.z) u.2.2.1 +
          Load.energy (core v.S v.w \ core v.R v.z) u.2.2.2.1) := by
  obtain ⟨i,o⟩ := phase_pair v fr gr
  obtain ⟨C,pc,bi⟩ := i.low ti L ε pe
  obtain ⟨F,pf,bo⟩ := o.low to' L ε pe
  refine ⟨max C F, pc.trans (le_max_left _ _),?_⟩
  intro u hu
  rw [Finset.sum_add_distrib]
  refine (add_le_add (bi _ _ hu.cv hu.ch.continuous hu.pi)
    (bo _ _ hu.cw hu.ck.continuous hu.po)).trans ?_
  rw [add_add_add_comm,mul_add,mul_add]
  exact add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (en_pos _ _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (en_pos _ _)))

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
