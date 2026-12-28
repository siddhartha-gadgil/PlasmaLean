/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteMass
public import PlasmaLean.Design.CircularMovingGraphWallAdvect

/-! # Density and magnetic integrability under a finite material slide -/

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


variable {D : Set Space} {B A : Space → Space} {T : Space ≃ₜ Space}

/-- A material rearrangement of a reference cell. The path need only fix
the cell as a set. Positivity of the Jacobian is used at the endpoint. -/
def MaterialPath (D : Set Space) (T : Space ≃ₜ Space) : Prop :=
  ∃ Φ : ℝ → Space ≃ₜ Space, Φ 0 = Homeomorph.refl _ ∧ Φ 1 = T ∧
    ContDiff ℝ 2 (fun p : ℝ × Space => Φ p.1 p.2) ∧
    (∀ t ∈ Icc (0:ℝ) 1, Φ t '' D = D) ∧
    ∀ x ∈ closure D, 0 < (fderiv ℝ T x).det

/-- The density relative to unit launch density, in Eulerian coordinates. -/
def density (T : Space ≃ₜ Space) (x : Space) :=
  (fderiv ℝ T (T.symm x)).det⁻¹

namespace MaterialPath

theorem endpoint (m : MaterialPath D T) :
    ContDiff ℝ 1 T ∧ T '' D = D ∧ ∀ x ∈ closure D, 0 < (fderiv ℝ T x).det := by
  obtain ⟨Φ,_,rfl,cp,inv,pos⟩ := m
  exact ⟨(cp.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num),
    inv 1 (right_mem_Icc.mpr zero_le_one),pos⟩

theorem mass (m : MaterialPath D T) (s : Side D B) (γ : ℝ) : Mass D γ (density T) := by
  obtain ⟨c,inv,pos⟩ := m.endpoint
  have k : T '' closure D = closure D := by rw [T.image_closure,inv]
  have pre : MapsTo T.symm (closure D) (closure D) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (show y ∈ T '' closure D by rwa [k])
    simpa using hx
  have p (x) (hx : x ∈ closure D) : 0 < density T x := inv_pos.mpr (pos _ (pre hx))
  have det := ContinuousLinearMap.continuous_det.comp (c.continuous_fderiv one_ne_zero)
  have cd : ContinuousOn (density T) (closure D) :=
    (det.comp T.symm.continuous).continuousOn.inv₀ (fun _ h => (pos _ (pre h)).ne')
  have d := side_int s cd
  refine ⟨(ae_restrict_mem s.md).mono (fun x hx => (p x (subset_closure hx)).le),d,
    side_int s (cd.rpow continuousOn_const (fun x hx => Or.inl (p x hx).ne')),?_⟩
  rw [integral_sub d (side_const s 1)]
  exact sub_eq_zero.mpr (advect_mass c inv s.md pos)

theorem push_mem (m : MaterialPath D T) (s : Side D B) :
    MemLp (pushField T B) 2 (volume.restrict D) := by
  obtain ⟨c,inv,pos⟩ := m.endpoint
  have cp := push_cont c (fun x hx => (pos x hx).ne') s.cont
  rw [T.image_closure,inv] at cp
  exact (shell_mem s.cp cp).mono_measure (Measure.restrict_mono subset_closure le_rfl)

end MaterialPath

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
