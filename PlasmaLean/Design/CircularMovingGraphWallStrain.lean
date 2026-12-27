/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallCloseStrain
public import PlasmaLean.Design.CircularMovingGraphEnergyLawFrozen
public import PlasmaLean.Design.CircularMovingGraphKineticMap
public import PlasmaLean.Design.CircularMovingGraphActiveDynamics

/-! # Linear physical strain maps at a conducting wall -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

abbrev Vectors := Label × Label × (Space → Space) × (Space → Space)

def motions (i o : CurvedFace) (Ψ : Space ≃ₜ Space) : Submodule ℝ Vectors where
  carrier := {a | PlasmaMotion i o Ψ a.1 a.2.1 a.2.2.1 a.2.2.2}
  zero_mem' := by
    change PlasmaMotion i o Ψ 0 0 0 0
    exact ⟨contDiff_const,contDiff_const,by simp,by simp,by simp⟩
  add_mem' := by
    rintro a b ⟨ca,da,pa,qa,ra⟩ ⟨cb,db,pb,qb,rb⟩
    refine ⟨ca.add cb,da.add db,?_,?_,?_⟩ <;>
      simp [inner_add_left,pa,qa,ra,pb,qb,rb]
  smul_mem' := by
    rintro c a ⟨ca,da,pa,qa,ra⟩
    refine ⟨(contDiff_const (c := c)).smul ca,(contDiff_const (c := c)).smul da,?_,?_,?_⟩ <;>
      simp [real_inner_smul_left,pa,qa,ra]

abbrev Motion (i o : CurvedFace) (Ψ : Space ≃ₜ Space) := ↥(motions i o Ψ)

def first (a : Motion i o Ψ) := a.val.1
def last (a : Motion i o Ψ) := a.val.2.1
def X (a : Motion i o Ψ) := a.val.2.2.1
def Y (a : Motion i o Ψ) := a.val.2.2.2

theorem valid (a : Motion i o Ψ) : PlasmaMotion i o Ψ (first a) (last a) (X a) (Y a) :=
  a.property

theorem labels (a : Motion i o Ψ) (reg : RegularMove Ψ) (oo : o.Outward (core o.R o.z)) :
    ContDiff ℝ 1 (first a) ∧ Periodic (first a) ∧ ContDiff ℝ 1 (last a) ∧ Periodic (last a) := by
  obtain ⟨Z,z⟩ := (valid a).launch oo isOpen_univ (subset_univ _)
  exact z.labels reg

abbrev Exterior (v : TraceVacuum l j A B G F) (W : Set Space) := W \ core v.S v.w

def response (a : Motion i o Ψ) : ShellL2 (Exterior v W) :=
  (u.stable _ _ _ _ (valid a)).1.exists.choose

theorem least (a : Motion i o Ψ) : WallResponse v H W (last a) (response u a) :=
  (u.stable _ _ _ _ (valid a)).1.exists.choose_spec

include u in
theorem compact : IsCompact (closure (Exterior v W)) :=
  u.wall.cp.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)

theorem ambient (a : Motion i o Ψ) :
    (∀ Z, ClosedTest (closure (Exterior v W)) Z → ∀ m : MemLp Z 2 (volume.restrict (Exterior v W)),
      ⟪response u a,m.toLp Z⟫ = -facePair (torusMap v.S v.w) (H+v.correction.Y) (last a) Z) ∧
    ∀ z, WallVacuum.Invisible (Exterior v W) z → ⟪response u a,z⟫ = 0 := by
  refine ⟨?_,fun z hz => least_orthogonal (compact u) (least u a) hz⟩
  intro Z c m
  rw [shell_inner]
  exact (least u a).1.2 Z c


include u in
private theorem face_int (a : Motion i o Ψ) {Z : Space → Space}
    (c : ClosedTest (closure (Exterior v W)) Z) :
    Integrable (fun t => last a t * ⟪faceJac (torusMap v.S v.w) t •
      (H+v.correction.Y) (torusMap v.S v.w t),Z (torusMap v.S v.w t)⟫) cellMeasure := by
  have inc : range (torusMap v.S v.w) ⊆ closure (Exterior v W) := by
    rintro z ⟨w,rfl⟩
    apply subset_closure
    rw [← u.last]
    unfold Exterior
    rw [← u.outer]
    constructor
    · apply u.gap
      rw [← u.outer,← Ψ.image_closure,o.closure_core_eq u.ref.oo]
      exact mem_image_of_mem _ (Or.inr (mem_range_self w))
    rintro ⟨z,hz,e⟩
    exact disjoint_left.mp o.core_off.symm (mem_range_self w)
      ((show z = o.toTestFace.map w from Ψ.injective e) ▸ hz)
  obtain ⟨Ω,vac,sub,_⟩ := u.pressure.2.2.1
  obtain ⟨L,_,s,cz,_⟩ := c
  have ck : ContDiff ℝ 3 (torusMap v.S v.w) := by
    rw [← u.last]
    exact (u.reg.point_smooth o).of_le (by norm_num)
  have cj := (moved_jac ck v.dom.outer.immersion).continuous
  have cy : ContinuousOn (H+v.correction.Y) Ω :=
    vac.contDiffOn.continuousOn.add v.correction.cy.continuous.continuousOn
  apply cell_integrable
  exact (labels a u.reg u.ref.oo).2.2.1.continuous.mul
    ((cj.smul (cy.comp_continuous ck.continuous
      (fun z => sub (v.dom.outside (mem_range_self z)).2))).inner
      (cz.continuousOn.comp_continuous ck.continuous (fun z => s (inc (mem_range_self z)))))

private theorem invisible_zero {D : Set Space} (cp : IsCompact (closure D)) {x : ShellL2 D}
    (zero : ∀ Z, ClosedTest (closure D) Z → ∀ m : MemLp Z 2 (volume.restrict D),
      ⟪x,m.toLp Z⟫ = 0)
    (orth : ∀ z, WallVacuum.Invisible D z → ⟪x,z⟫ = 0) : x = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  apply orth x
  intro a ca
  have m := (ca.mem cp).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  rw [← shell_inner x m]
  exact zero a ca m

def responseMap : Motion i o Ψ →ₗ[ℝ] ShellL2 (Exterior v W) where
  toFun := response u
  map_add' a b := by
    apply sub_eq_zero.mp
    apply invisible_zero (compact u)
    · intro Z c m
      rw [inner_sub_left,inner_add_left,(ambient u _).1 Z c m,
        (ambient u _).1 Z c m,(ambient u _).1 Z c m]
      have e : last (a+b) = last a + last b := rfl
      simp only [e,facePair,Pi.add_apply,add_mul]
      erw [integral_add (face_int u a c) (face_int u b c)]
      simp only [Pi.add_apply]
      ring
    intro z hz
    rw [inner_sub_left,inner_add_left,(ambient u _).2 z hz,(ambient u _).2 z hz,
      (ambient u _).2 z hz,add_zero,sub_self]
  map_smul' r a := by
    apply sub_eq_zero.mp
    apply invisible_zero (compact u)
    · intro Z c m
      rw [inner_sub_left,real_inner_smul_left,(ambient u _).1 Z c m,(ambient u _).1 Z c m]
      have e : last (r • a) = r • last a := rfl
      simp only [e,facePair,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,RingHom.id_apply]
      ring
    intro z hz
    rw [inner_sub_left,real_inner_smul_left,(ambient u _).2 z hz,(ambient u _).2 z hz,
      mul_zero,sub_self]

end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
