/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphReduction
public import PlasmaLean.Design.CircularMovingGraphAdmissibleLinear
public import PlasmaLean.Design.CircularMovingGraphEnergyLawAction
public import PlasmaLean.Design.CircularMovingGraphFullGardingAction
public import PlasmaLean.Design.CircularMovingGraphReductionMatrix

/-! # Exact reduction of the realized ideal action to attainable low traces -/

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
    (μ γ p q : ℝ) (hc : ContinuousOn H K) (L : Finset FaceMode)

/-- The infimum over fixed low traces forms a quadratic form on the attainable
trace space. Approximation to arbitrary precision requires no minimizing motion. -/
def ExactReduction : Prop :=
  ∃ F : QuadraticForm ℝ (lowTrace v H N M hc L).range,
    (∀ y, F y = Reduction.lower (lowTrace v H N M hc L).rangeRestrict
      (fun u => action v H N M μ γ p q u.val) y) ∧
    (∀ y, ∀ ε : ℝ, 0 < ε → ∃ u : motions v H N M hc,
      lowTrace v H N M hc L u = y.val ∧ action v H N M μ γ p q u.val < F y + ε) ∧
    ((∀ y, 0 ≤ F y) ↔ ∀ u, Admissible v H N M u → 0 ≤ action v H N M μ γ p q u)

/-- A lower bound in finitely many modes bounds every fiber separately.
The three quadratic identities then descend to the infimum. -/
theorem exact_reduction
    (ci : Continuous (normalJump (Forms.torusMap v.R v.z) N v.F v.G))
    (co : Continuous (normalJump (Forms.torusMap v.S v.w) M v.G (H+v.correction.Y)))
    {C : ℝ} (bound : ∀ u, Admissible v H N M u →
      -(C * ∑ r ∈ L, (‖loadCoeff u.1 r‖^2 + ‖loadCoeff u.2.1 r‖^2)) ≤
        action v H N M μ γ p q u) :
    ExactReduction v H N M μ γ p q hc L := by
  let T := lowTrace v H N M hc L
  let Q := fun u : motions v H N M hc => action v H N M μ γ p q u.val
  have adm (u : motions v H N M hc) : Admissible v H N M u.val := u.property
  have data : Reduction.Data T.rangeRestrict Q := by
    refine ⟨by rintro ⟨_,w,rfl⟩; exact ⟨w,rfl⟩, ?_, fun a x => action_smul μ γ p q a (adm x),
      fun x y => action_parallelogram μ γ p q (adm x) (adm y) ci co,
      fun a x y => action_cross μ γ p q a (adm x) (adm y) ci co⟩
    rintro ⟨_,w,rfl⟩
    refine ⟨-(C * ∑ r ∈ L, (‖loadCoeff w.val.1 r‖^2 + ‖loadCoeff w.val.2.1 r‖^2)),?_⟩
    intro x e
    have a : T x = T w := congrArg Subtype.val e
    refine le_trans (le_of_eq ?_) (bound x.val (adm x))
    congr 2
    apply Finset.sum_congr rfl
    intro r hr
    have one : loadCoeff w.val.1 r = loadCoeff x.val.1 r :=
      congrFun (congrArg Prod.fst a.symm) ⟨r,hr⟩
    have two : loadCoeff w.val.2.1 r = loadCoeff x.val.2.1 r :=
      congrFun (congrArg Prod.snd a.symm) ⟨r,hr⟩
    rw [one,two]
  refine ⟨data.form, fun _ => rfl, ?_, data.nonneg_iff.trans ?_⟩
  · intro y ε pε
    obtain ⟨x,e,h⟩ := data.approx y pε
    exact ⟨x,congrArg Subtype.val e,h⟩
  · exact ⟨fun a u hu => a ⟨u,hu⟩,fun a x => a x.val (adm x)⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
