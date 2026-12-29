/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditPrimitive

/-! # The full infinitesimal generator of the physical wave group -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

variable {E R : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup R] [InnerProductSpace ℝ R] [CompleteSpace R]
    {J : R →L[ℝ] E} {x z : R} {y w : E} {f a : ℝ → R} {g d : ℝ → E}

/-- Polarization of the energy after subtracting the auxiliary mass term. -/
def form (J : R →L[ℝ] E) (x h : R) : ℝ := ⟪x,h⟫ - ⟪J x,J h⟫

/-- The graph of the nonnegative operator defined by the form. -/
def Represents (J : R →L[ℝ] E) (x : R) (w : E) :=
  ∀ h : R, form J x h = ⟪w,J h⟫

theorem represents_iff : Represents J x w ↔ J.adjoint (-w) = -x + J.adjoint (J x) := by
  constructor
  · intro h
    apply ext_inner_right ℝ
    intro v
    rw [inner_add_left,inner_neg_left,ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left,inner_neg_left,← h,form]
    ring
  intro p v
  have n := congrArg (fun z : R => ⟪z,v⟫) p
  simp only [inner_add_left,inner_neg_left,ContinuousLinearMap.adjoint_inner_left] at n
  unfold form
  linarith

omit [CompleteSpace E] [CompleteSpace R] in
theorem represents_unique (h : Represents J x w) (k : Represents J x y) (d : DenseRange J) :
    w = y := by
  apply ext_inner_right ℝ
  intro v
  exact d.induction_on (p:=fun v => ⟪w,v⟫ = ⟪y,v⟫) v
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun a => (h a).symm.trans (k a))

variable (r : WaveGroup J)

theorem orbit (x : R) (y : E) :
    Global J x y (fun t => (r.run t (x,y)).1) (fun t => (r.run t (x,y)).2) :=
  (r.solve _ _ _ _).mpr fun _ => rfl

/-- Motion with data in the generator domain has an everywhere strong
derivative, which is itself the wave launched at the initial derivative. -/
theorem derivative (p : J z = y) (q : Represents J x w) (t : ℝ) :
    HasDerivAt (fun a => r.run a (x,y)) (r.run t (z,-w)) t := by
  have a := orbit r z (-w)
  have b := integrated a p (represents_iff.mp q)
  have e := (r.solve _ _ _ _).mp b
  simp_rw [e]
  exact (primitive_rate _ a.cu t).prodMk (primitive_rate _ a.cv t)

theorem generator :
    HasDerivAt (fun t => r.run t (x,y)) (z,-w) 0 ↔
      J z = y ∧ Represents J x w := by
  constructor
  · intro h
    have a := orbit r x y
    have m := (ContinuousLinearMap.fst ℝ R E).hasFDerivAt.comp_hasDerivAt 0 h
    have n := (ContinuousLinearMap.snd ℝ R E).hasFDerivAt.comp_hasDerivAt 0 h
    have p := (J.hasFDerivAt.comp_hasDerivAt 0 m).unique (a.du 0)
    have q := (J.adjoint.hasFDerivAt.comp_hasDerivAt 0 n).unique (a.dv 0)
    rw [r.start] at p q
    exact ⟨p,represents_iff.mpr q⟩
  rintro ⟨p,q⟩
  simpa only [r.start] using derivative r p q 0

/-- In mass coordinates the domain is precisely D(A) × range(J). -/
theorem domain :
    DifferentiableAt ℝ (fun t => r.run t (x,y)) 0 ↔
      (∃ w, Represents J x w) ∧ y ∈ range J := by
  constructor
  · intro h
    have a := h.hasDerivAt
    generalize deriv (fun t => r.run t (x,y)) (0:ℝ) = v at a
    obtain ⟨z,d⟩ := v
    obtain ⟨p,q⟩ := (generator (z:=z) (w:=-d) r).mp (by simpa only [neg_neg] using a)
    exact ⟨⟨-d,q⟩,z,p⟩
  rintro ⟨⟨w,q⟩,z,p⟩
  exact ((generator r).mpr ⟨p,q⟩).differentiableAt

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
