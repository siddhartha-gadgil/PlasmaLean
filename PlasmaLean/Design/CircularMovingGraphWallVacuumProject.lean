/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphIdealMoved
public import PlasmaLean.Design.CircularWallLeastShell

/-! # Minimum energy at fixed closed-test moments in a bounded wall domain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace


namespace WallVacuum
variable {D : Set Space} {B : Space → Space}

def Invisible (D : Set Space) (z : ShellL2 D) : Prop :=
  ∀ A, ClosedTest (closure D) A → (∫ x in D, ⟪z x,A x⟫) = 0

def Same (D : Set Space) (B V : Space → Space) : Prop :=
  ∀ A, ClosedTest (closure D) A → (∫ x in D, ⟪V x,A x⟫) = ∫ x in D, ⟪B x,A x⟫

def tests (D : Set Space) : Set (ShellL2 D) :=
  {w | ∃ A, ClosedTest (closure D) A ∧
    ∃ h : MemLp A 2 (volume.restrict D), h.toLp A = w}

abbrev invisibleSpace (D : Set Space) := (Submodule.span ℝ (tests D))ᗮ

def project (D : Set Space) : ShellL2 D →L[ℝ] ShellL2 D :=
  ContinuousLinearMap.id ℝ _ - (invisibleSpace D).starProjection

theorem mem_iff (cp : IsCompact (closure D)) (z : ShellL2 D) :
    z ∈ invisibleSpace D ↔ Invisible D z := by
  constructor
  · intro h A c
    have m := (c.mem cp).mono_measure (Measure.restrict_mono subset_closure le_rfl)
    rw [← shell_inner z m]
    exact Submodule.inner_left_of_mem_orthogonal
      (Submodule.subset_span (show m.toLp A ∈ tests D from ⟨A,c,m,rfl⟩)) h
  intro h
  have incl : Submodule.span ℝ (tests D) ≤ (ℝ ∙ z)ᗮ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨A,c,m,rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [shell_inner,h A c]
  exact fun w hw => Submodule.mem_orthogonal_singleton_iff_inner_left.mp (incl hw)

theorem same_iff (cp : IsCompact (closure D)) (m : MemLp B 2 (volume.restrict D))
    (v : ShellL2 D) : Same D B v ↔ v - m.toLp B ∈ invisibleSpace D := by
  rw [mem_iff cp]
  have e (A) (c : ClosedTest (closure D) A) :
      (∫ x in D, ⟪(v - m.toLp B : ShellL2 D) x,A x⟫) =
      (∫ x in D, ⟪v x,A x⟫) - ∫ x in D, ⟪B x,A x⟫ := by
    have t := (c.mem cp).mono_measure (Measure.restrict_mono subset_closure le_rfl)
    rw [← shell_inner _ t,inner_sub_left,shell_inner,shell_inner]
    congr 1
    exact integral_congr_ae (m.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
  exact ⟨fun h A c => (e A c).trans (sub_eq_zero.mpr (h A c)),
    fun h A c => sub_eq_zero.mp ((e A c).symm.trans (h A c))⟩

theorem project_same (cp : IsCompact (closure D)) (m : MemLp B 2 (volume.restrict D)) :
    Same D B (project D (m.toLp B)) := by
  apply (same_iff cp m _).mpr
  change m.toLp B - (invisibleSpace D).starProjection (m.toLp B) - m.toLp B ∈ _
  rw [sub_right_comm,sub_self,zero_sub]
  exact (invisibleSpace D).neg_mem ((invisibleSpace D).starProjection_apply_mem _)

theorem orthogonal (v : ShellL2 D) {z : ShellL2 D} (h : z ∈ invisibleSpace D) :
    ⟪project D v,z⟫ = 0 :=
  Submodule.inner_left_of_mem_orthogonal h
    (Submodule.sub_starProjection_mem_orthogonal (K := invisibleSpace D) v)

theorem minimal (cp : IsCompact (closure D)) (m : MemLp B 2 (volume.restrict D))
    (v : ShellL2 D) (hv : Same D B v) :
    ‖v‖^2 = ‖project D (m.toLp B)‖^2 + ‖v - project D (m.toLp B)‖^2 := by
  have sub := (invisibleSpace D).sub_mem ((same_iff cp m v).mp hv)
    ((same_iff cp m _).mp (project_same cp m))
  rw [sub_sub_sub_cancel_right] at sub
  simpa only [add_sub_cancel,sq] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (project D (m.toLp B))
      (v - project D (m.toLp B)) (orthogonal (m.toLp B) sub)

private theorem norm_energy (U : Set Space) (X : ShellL2 U) :
    Load.energy U X = ‖X‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Load.energy,real_inner_self_eq_norm_sq]

private theorem norm_energy_apply {U : Set Space} {X : Space → Space}
    (m : MemLp X 2 (volume.restrict U)) :
    Load.energy U X = ‖m.toLp X‖^2 := by
  rw [← norm_energy]
  exact integral_congr_ae (m.coeFn_toLp.symm.mono fun x e => by dsimp only; rw [e])

theorem energy_project {U : Set Space} {X : Space → Space}
    (m : MemLp X 2 (volume.restrict U)) {M : ShellL2 U}
    (cp : IsCompact (closure U)) (mb : MemLp B 2 (volume.restrict U))
    (p : M = project U (mb.toLp B)) (same : Same U B X) :
    Load.energy U X = Load.energy U M + Load.energy U (X-M) ∧
    Load.energy U M ≤ Load.energy U X ∧
    (Load.energy U X = Load.energy U M ↔ X =ᵐ[volume.restrict U] M) := by
  have h : Same U B (m.toLp X) := by
    intro A ca
    refine Eq.trans ?_ (same A ca)
    exact integral_congr_ae (m.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
  have proj : (Lp.memLp M).toLp _ = M := Lp.ext (Lp.memLp M).coeFn_toLp
  rw [norm_energy_apply m,norm_energy U M,norm_energy_apply (m.sub (Lp.memLp M)),
    MemLp.toLp_sub m (Lp.memLp M),proj]
  have split : ‖m.toLp X‖^2 = ‖M‖^2 + ‖m.toLp X - M‖^2 := by
    rw [p]
    exact minimal cp mb _ h
  refine ⟨split,by linarith [sq_nonneg ‖m.toLp X - M‖],?_⟩
  constructor
  · intro eq
    have z : ‖m.toLp X - M‖ = 0 := by nlinarith
    have h := sub_eq_zero.mp (norm_eq_zero.mp z)
    rw [← h]
    exact m.coeFn_toLp.symm
  · intro eq
    rw [show m.toLp X = M from Lp.ext (m.coeFn_toLp.trans eq)]


end WallVacuum

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
