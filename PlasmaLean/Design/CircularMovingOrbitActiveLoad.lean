/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitProjected
public import PlasmaLean.Design.CircularMovingOrbitActive

/-! # Regularity of the compactly supported projected load -/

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

variable {q n : ℕ} {U K : Set Space} {F : Space → ℝ → Space} {f : ℝ → gradientSpace U}


open scoped ShapeCoefficient
variable {P Q : AmbientShift} {L S V : Set Space} {B Y : Space → Space}
  {A : ShapeCoefficient} {v : gradientSpace U}

theorem projected_half (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
    (hs : IsCompact S) (off : ∀ x, x ∉ S → ∀ t, A (P.move t x) = 0)
    (a : ActiveField S V P A) (cy : ContDiff ℝ 19 Y)
    (rep : ∀ u : potentials, ⟪v,testMap U u⟫ =
      ∫ x in U, ⟪A x (Y x),gradient u.val x⟫) :
    HalfOrbit 18 (fun t => P.pullGradient U t v) := by
  have p : LimitedProfile S (fun x t => P.piolaMatrix t x) :=
    LimitedProfile.smooth hs ((P.piolaMatrix_smooth.of_le (by simp)).comp
      (contDiff_snd.prodMk contDiff_fst))
  have b : LimitedProfile S (fun x t => Y (P.move t x)) :=
    LimitedProfile.smooth hs (cy.comp ((P.smooth.of_le (by simp)).comp
      (contDiff_snd.prodMk contDiff_fst)))
  let J := (ContinuousLinearMap.apply ℝ (E' := Space) Space).flip
  let G := fun x t => P.piolaMatrix t x (A (P.move t x) (Y (P.move t x)))
  have c : LimitedProfile S G := p.bilinear hs J (a.limit.bilinear hs J b)
  have cost (k) (hk : k ≤ 18+1) :
      DyCost 18 k S (fun j x => Δ_[dyStep j] ^[k] (G x) 0) := by
    simpa only [zero_smul] using c.cost k 0 (by omega)
  have z (x) (hx : x ∉ S) (t) : G x t = 0 := by simp [G,off x hx t]
  have e (t : ℝ) (u : potentials) :
      ⟪P.translatedLoad v t,testMap U u⟫ = ∫ x in U, ⟪G x t,gradient u.val x⟫ := by
    rw [translatedLoad,ContinuousLinearMap.adjoint_inner_left,P.pullGradient_test mu inv,rep,
      P.piola_test mu inv]
  have r := local_load_profile hs c.cont cost z e
  exact half_of_translated mu inv r.1 r.2

/-- Only the reference field near the support of the matrix needs classical
regularity. Its size at infinity plays no part in this conclusion. -/
theorem regular_graphLoad (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
    (cp : IsCompact K) (inq : ∀ t, Q.move t '' U = U)
    (nz : ∀ x ∈ K, P.angularNormal Q x ≠ 0) (hL : IsCompact L) (hs : IsCompact S)
    (m : MemLp B 2 (volume.restrict (U ∩ L))) (off : ∀ x, x ∉ L → A x = 0)
    (reg : Reference19 (closure U) L B)
    (fixP : ∀ x, x ∉ S → ∀ t, A (P.move t x) = 0)
    (fixQ : ∀ x, x ∉ S → ∀ t, A (Q.move t x) = 0)
    (a : ActiveField S V P A) (b : ActiveField S V Q A) :
    RegularOrbit P Q K (graphLoad hL m A) := by
  obtain ⟨Y,cy,e⟩ := projected_source mu hL m off reg
  exact ⟨projected_words mu inv cp inq nz hL off (by simpa using a.base.smooth) cy e,
    projected_half mu inv hs fixP a cy e,projected_half mu inq hs fixQ b cy e⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
