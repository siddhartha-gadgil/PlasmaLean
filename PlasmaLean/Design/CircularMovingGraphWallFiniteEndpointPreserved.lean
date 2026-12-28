/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEndpointPairing

/-! # Physical flux and particle number for smooth endpoints -/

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


variable {D K W : Set Space} {V B A L X : Space → Space} {T Φ : Space ≃ₜ Space}
    {δ : ℝ}

namespace Slip

theorem regular (m : Slip D δ T) : ContDiff ℝ 1 T := m.smooth.of_le (by norm_num)

theorem mass (m : Slip D δ T) (s : Side D B) (γ : ℝ) : Mass D γ (density T) := by
  have k : T '' closure D = closure D := by rw [T.image_closure,m.keep]
  have c := Euler.density_cont m.regular m.positive
  have p := Euler.density_pos m.positive
  rw [k] at c p
  have d := side_int s c
  refine ⟨(ae_restrict_mem s.md).mono (fun x hx => (p x (subset_closure hx)).le),d,
    side_int s (c.rpow continuousOn_const (fun x hx => Or.inl (p x hx).ne')),?_⟩
  rw [integral_sub d (side_const s 1)]
  exact sub_eq_zero.mpr (advect_mass m.regular m.keep s.md m.positive)

theorem push_mem (m : Slip D δ T) (s : Side D B) :
    MemLp (pushField T B) 2 (volume.restrict D) := by
  have cp := push_cont m.regular (fun x hx => (m.positive x hx).ne') s.cont
  rw [T.image_closure,m.keep] at cp
  exact (shell_mem s.cp cp).mono_measure (Measure.restrict_mono subset_closure le_rfl)

theorem preserved (m : Slip D δ T) (e : Relation.EqvGen (Endpoint.Step D) id ⇑T)
    (s : Side D B) (no : NoThrough D K B) : Preserved D (pushField T B - B) := by
  have n := m.push_mem s
  refine ⟨n.sub (side_mem s),?_⟩
  intro A ext z
  have ma : MemLp A 2 (volume.restrict D) := by
    obtain ⟨_,_,sub,c⟩ := ext
    exact (shell_mem s.cp (c.continuousOn.mono sub)).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  simp only [Pi.sub_apply,inner_sub_left]
  rw [integral_sub (pair_int n ma) (pair_int (side_mem s) ma),m.pairing e s no ext z,sub_self]

theorem mono {ε : ℝ} (m : Slip D δ T) (le : δ ≤ ε) : Slip D ε T :=
  ⟨m.smooth,m.keep,m.positive,fun x hx => (m.near x hx).trans le⟩

theorem moved (m : Slip D δ T) (Φ : Space ≃ₜ Space) : T.trans Φ '' D = Φ '' D := by
  change (fun x => Φ (T x)) '' D = _
  rw [← image_image,m.keep]

theorem moved_positive (m : Slip D δ T) (w : Chart W V Φ) :
    ∀ x ∈ closure D, 0 < (fderiv ℝ (T.trans Φ) x).det := by
  intro x hx
  rw [Euler.det_comp m.regular (w.smooth.of_le (by norm_num)),w.jac]
  exact mul_pos (w.pos _) (m.positive _ hx)

theorem energy (a : Slip D δ T) (w : Chart W V Φ) (s : Side D B) (p γ : ℝ) :
    excess D V B (pushField T B - B) (density T) p γ =
      plasmaEnergy D B (T.trans Φ) p γ - plasmaEnergy D B (Homeomorph.refl _) p γ := by
  have d (x : Space) (_ : x ∈ D) :=
    (w.smooth.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt (s := D)
  rw [excess,Euler.reference,plasmaEnergy,a.moved,
    integral_image_eq_integral_abs_det_fderiv_smul volume s.md d Φ.injective.injOn]
  exact congrArg (· - _) (setIntegral_congr_fun s.md
    fun x _ => (Euler.pullback a.regular w B p γ x).symm)

end Slip

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
