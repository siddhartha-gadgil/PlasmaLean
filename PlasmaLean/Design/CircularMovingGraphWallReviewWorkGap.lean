/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewPath
public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewVacuumMaps

/-! # Identifying the moving gap energy on the physical domain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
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
variable {B V : Space → Space} {x : Space}

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)

variable {X Y : Space → Space} {f g : Label} {Φ : ℝ → Space ≃ₜ Space}

namespace Review
open Nonlinear WallVacuum

variable {X Y : Space → Space} {Φ : Space ≃ₜ Space} {E : Set Space}

/-- Integrated Piola transport respects representatives and a change of a
null part of the boundary. -/
theorem moved_equal (md : MeasurableSet D) (me : MeasurableSet E) (c : ContDiff ℝ 2 Φ)
    (a : D =ᵐ[volume] E) (e : X =ᵐ[volume.restrict D] Y) :
    Load.energy (Φ '' D) (pushField Φ X) = Load.energy (Φ '' E) (pushField Φ Y) := by
  have h : ∀ x, HasFDerivAt Φ (fderiv ℝ Φ x) x := fun x =>
    (c.differentiable (by norm_num) x).hasFDerivAt
  unfold Load.energy
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume md
      (fun x _ => (h x).hasFDerivWithinAt) Φ.injective.injOn,
    integral_image_eq_integral_abs_det_fderiv_smul volume me
      (fun x _ => (h x).hasFDerivWithinAt) Φ.injective.injOn,
    ← Measure.restrict_congr_set a]
  refine integral_congr_ae ?_
  filter_upwards [e] with x eq
  simp only [pushField,Φ.symm_apply_apply,eq]

/-- Compatible moments pass from the partition to the open gap and back. -/
theorem transfer_same (a : D =ᵐ[volume] E) (s : closure D = closure E)
    (e : X =ᵐ[volume.restrict D] Y) (h : Same D B X) : Same E B Y := by
  intro F t
  rw [← s] at t
  rw [← Measure.restrict_congr_set a,← h F t]
  exact integral_congr_ae (e.mono fun _ p => by simp only [p])

/-- A minimum on reference L² fields gives the minimum over all actual
admissible physical fields, including after the sheet has been removed. -/
theorem moved_least (g : Side E B) (md : MeasurableSet D)
    (a : D =ᵐ[volume] E) (s : closure D = closure E)
    (w : Chart W V Φ) {m : ℝ} (z : ShellL2 D) (h : Same D B z)
    (e : Load.energy (Φ '' D) (pushField Φ z) = m)
    (l : ∀ y : ShellL2 D, Same D B y → y ≠ z → m < Load.energy (Φ '' D) (pushField Φ y)) :
    IsLeast {q | ∃ Y, Nonlinear.Allowed E Φ B Y ∧ Load.energy (Φ '' E) Y = q} m := by
  have r : MemLp (⇑z) 2 (volume.restrict E) := by
    rw [← Measure.restrict_congr_set a]
    exact Lp.memLp z
  have n := null_difference g.cp (side_mem g) r (transfer_same a s EventuallyEq.rfl h)
  refine ⟨⟨pushField Φ z,(allowed_iff g w).mpr ⟨_,n,by rw [add_sub_cancel]⟩,
    (moved_equal md g.md w.smooth a EventuallyEq.rfl).symm.trans e⟩,?_⟩
  rintro _ ⟨Y,j,rfl⟩
  obtain ⟨X,u,rfl⟩ := (allowed_iff g w).mp j
  have b : MemLp (B+X) 2 (volume.restrict D) := by
    rw [Measure.restrict_congr_set a]
    exact (side_mem g).add u.mem
  let y := b.toLp (B+X)
  have d : ⇑y =ᵐ[volume.restrict D] B+X := b.coeFn_toLp
  rw [← moved_equal md g.md w.smooth a d]
  by_cases eq : y = z
  · rw [eq,e]
  have t : B + X =ᵐ[volume.restrict E] ⇑y := by
    rw [← Measure.restrict_congr_set a]
    exact d.symm
  exact (l y (transfer_same a.symm s.symm t (u.same g.cp (side_mem g))) eq).le

end Review

end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
