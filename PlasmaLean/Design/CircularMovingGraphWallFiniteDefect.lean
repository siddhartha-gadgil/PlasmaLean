/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteMeasured

/-! # An estimate of the actual field on a moved cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

variable {B V U : Space → Space} {x : Space} {D W : Set Space}
    {Φ : Space ≃ₜ Space} {p γ h K : ℝ}

theorem prediction_mem (s : Side D B) (cv : ContDiff ℝ 2 V) (Φ : Space ≃ₜ Space) :
    MemLp (prediction Φ V B) 2 (volume.restrict (Φ '' D)) := by
  obtain ⟨Ω,op,i,cb⟩ := s.ext
  have t : MapsTo Φ.symm (Φ '' closure D) (closure D) := by
    rintro _ ⟨x,h,rfl⟩
    simpa using h
  have c := Φ.symm.continuous.continuousOn (s:=Φ '' closure D)
  have d := ((cb.continuousOn_fderiv_of_isOpen op le_rfl).mono i).comp c t
  have j : ContinuousOn (prediction Φ V B) (Φ '' closure D) :=
    (s.cont.comp c t).add (d.clm_apply (cv.continuous.comp Φ.symm.continuous).continuousOn)
  exact (shell_mem (s.cp.image Φ.continuous) j).mono_measure
    (Measure.restrict_mono (image_mono subset_closure) le_rfl)

def defect (D : Set Space) (Φ : Space ≃ₜ Space) (V B Y : Space → Space) :=
  Load.energy (Φ '' D) (Y-prediction Φ V B)

theorem defect_bound (s : Side D B) (w : Chart W V Φ)
    (cv : ContDiff ℝ 2 V) (z : Size V h) (k : 0 ≤ K)
    (l : h ≤ 1) (tiny : 2*(2+K)*h ≤ 1/4) (t : Uniform D B p K)
    (u : NullFlux D U) :
    defect D Φ V B (pushField Φ (B+U)) ≤
      16*Load.energy D (response V B U) + volume.real D * (cubic K*h^3) := by
  have c : ContDiff ℝ 1 Φ := w.smooth.of_le (by norm_num)
  have d (x : Space) (_ : x ∈ D) :=
    (c.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt (s := D)
  have m := transport_mem s.cp s.md c (w.backward.of_le (by norm_num)) ((side_mem s).add u.mem)
  have i := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume s.md d
    Φ.injective.injOn _).mp (square_int (m.sub (prediction_mem s cv Φ)))
  have a := (square_int (show MemLp (response V B U) 2 (volume.restrict D) from
    u.mem.add (frozen_mem s (cv.of_le (by norm_num))))).const_mul (16:ℝ)
  have b := side_const s (cubic K*h^3)
  unfold defect Load.energy
  erw [integral_image_eq_integral_abs_det_fderiv_smul volume s.md d Φ.injective.injOn,
    ← integral_const_mul,← smul_eq_mul (volume.real D) (cubic K*h^3),← setIntegral_const,
    ← integral_add a b]
  apply setIntegral_mono_on i (a.add b) s.md
  intro x hx
  obtain ⟨Ω,o,sub,cb⟩ := s.ext
  have db := (cb.contDiffAt (o.mem_nhds (sub (subset_closure hx)))).differentiableAt one_ne_zero
  have dv := cv.differentiable (by norm_num) x
  simp only [Pi.add_apply,Pi.sub_apply,smul_eq_mul,w.jac,abs_of_pos (w.pos x)]
  exact (t cv z l x hx).measured w dv db (s.div x hx) U ((norm_nonneg _).trans (z x).1) l k tiny

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
