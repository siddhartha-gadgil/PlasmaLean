/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEndpoint

/-! # Factoring directly supplied material maps through the geometry chart -/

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


/-- Endpoint data in physical coordinates. The final cell is prescribed
as a set, independently of the parametrization of the material boundary. -/
structure Deforms (D E : Set Space) (ε : ℝ) (P : Space ≃ₜ Space) : Prop where
  smooth : ContDiff ℝ 2 P
  image : P '' D = E
  positive : ∀ x ∈ closure D, 0 < (fderiv ℝ P x).det
  near : ∀ x ∈ D, ‖P x - x‖ ≤ ε

section One

variable {D W : Set Space} {V : Space → Space} {P Φ : Space ≃ₜ Space} {η : ℝ}

/-- The residual slip is controlled only by the displacements of the
material particles and the graph chart. -/
theorem Deforms.factor (m : Deforms D (Φ '' D) (η/2) P)
    (w : Chart W V Φ) (small : Size V (η/2)) :
    ∃ T : Space ≃ₜ Space, Slip D η T ∧ T.trans Φ = P := by
  let T := P.trans Φ.symm
  have e : T.trans Φ = P := Homeomorph.ext fun x => Φ.apply_symm_apply (P x)
  have c : ContDiff ℝ 2 T := w.backward.comp m.smooth
  have r (x : Space) : T x + V (T x) = P x := by
    rw [← w.chart]
    exact Φ.apply_symm_apply (P x)
  refine ⟨T,⟨c,?_,?_,?_⟩,e⟩
  · have k : Φ '' T '' D = Φ '' D := by
      rw [image_image]
      change T.trans Φ '' D = _
      rw [e,m.image]
    exact (image_injective.mpr Φ.injective) k
  · intro x hx
    have k := m.positive x hx
    rw [← e,Euler.det_comp (c.of_le (by norm_num)) (w.smooth.of_le (by norm_num)),
      w.jac] at k
    exact pos_of_mul_pos_right k (w.pos _).le
  · intro x hx
    have h : T x - x = (P x - x) - V (T x) := by rw [← r x]; abel
    rw [h]
    exact (norm_sub_le _ _).trans
      ((add_le_add (m.near _ hx) (small _).1).trans_eq (add_halves η))

theorem Chart.deforms (w : Chart W V Φ) (small : Size V η) (D : Set Space) :
    Deforms D (Φ '' D) η Φ := by
  refine ⟨w.smooth,rfl,?_,?_⟩
  · intro x _
    rw [w.jac]
    exact w.pos _
  intro x _
  rw [w.chart,add_sub_cancel_left]
  exact (small _).1

end One

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {T S Φ : Space ≃ₜ Space}


/-- Total density error using only the supplied material maps. -/
def materialDensityError (v : TraceVacuum l j A M G F) (P Q : Space ≃ₜ Space) :=
  (∫ y in P '' core v.R v.z, |density P y-1|) +
  (∫ y in Q '' (core v.S v.w \ core v.R v.z), |density Q y-1|)

theorem material_density {η : ℝ}
    (a : Slip (core v.R v.z) η T)
    (d : Slip (core v.S v.w \ core v.R v.z) η S) (Φ : Space ≃ₜ Space) :
    materialDensityError v (T.trans Φ) (S.trans Φ) = densityError v T S Φ := by
  rw [materialDensityError,a.moved,d.moved,image_sdiff Φ.injective,densityError]

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
