/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFourierDensity

/-! # Extension of the pressure identity by uniform first-derivative approximation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip




namespace FourierTest

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : (Plane → ℝ) → E} {L : (Plane → ℝ) → ℝ}

def Represents (L : (Plane → ℝ) → ℝ) (f h : Plane → ℝ) : Prop :=
  L h = ∫ z, h z * f z ∂cellMeasure

def Close (h g : Plane → ℝ) (ε : ℝ) : Prop :=
  ∀ z, ‖h z - g z‖ ≤ ε ∧ ‖fderiv ℝ h z - fderiv ℝ g z‖ ≤ ε

theorem per_sub {h g : Plane → ℝ} (p : Periodic h) (q : Periodic g) :
    Periodic (h-g) :=
  ⟨fun x y => by simp [p.first,q.first],fun x y => by simp [p.second,q.second]⟩

theorem linear_sub (a : SmoothOrbit M L) {h g : Plane → ℝ}
    (c : ContDiff ℝ 2 h) (p : Periodic h) (d : ContDiff ℝ 2 g) (q : Periodic g) :
    L (h-g) = L h - L g := by
  have u := a.add (h-g) g (c.sub d) (per_sub p q) d q
  rw [sub_add_cancel] at u
  exact eq_sub_of_add_eq u.symm

theorem limit (a : SmoothOrbit M L) {f h : Plane → ℝ} (cf : Continuous f)
    (ch : ContDiff ℝ 2 h) (ph : Periodic h)
    (app : ∀ ε > (0:ℝ), ∃ g, ContDiff ℝ 2 g ∧ Periodic g ∧
      Represents L f g ∧ Close h g ε) : Represents L f h := by
  obtain ⟨B,p,b⟩ := test_bound a
  let A := ∫ z, ‖f z‖ ∂cellMeasure
  have pA : 0 ≤ A := integral_nonneg (fun z => norm_nonneg _)
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro ε pe
  let δ := ε / (B+A+1)
  have pd : 0 < δ := by unfold δ; positivity
  obtain ⟨g,cg,pg,eq,v⟩ := app δ pd
  have l := b (h-g) (ch.sub cg) (per_sub ph pg) δ pd.le (fun z => by
    rw [fderiv_sub ((ch.differentiable (by norm_num)) z) ((cg.differentiable (by norm_num)) z)]
    exact v z)
  have d : ‖∫ z, (h-g) z * f z ∂cellMeasure‖ ≤ δ * A := by
    unfold A
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le ((cell_integrable cf.norm).const_mul _)
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (v z).1 (norm_nonneg _)
  have u : L h - (∫ z, h z * f z ∂cellMeasure) =
      L (h-g) - (∫ z, (h-g) z * f z ∂cellMeasure) := by
    rw [linear_sub a ch ph cg pg]
    simp only [Pi.sub_apply,sub_mul]
    rw [integral_sub (f:=fun z => h z*f z) (g:=fun z => g z*f z) (cell_integrable (ch.continuous.mul cf))
      (cell_integrable (cg.continuous.mul cf))]
    unfold Represents at eq
    rw [eq]
    ring
  rw [u,zero_add]
  refine (norm_sub_le _ _).trans ((add_le_add l d).trans ?_)
  have z : δ * (B+A+1) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith

end FourierTest

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
