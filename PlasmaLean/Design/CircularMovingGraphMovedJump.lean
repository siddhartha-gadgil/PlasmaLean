/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMovedJumpTest
public import PlasmaLean.Design.CircularMovingGraphMovedTrace

/-! # Normal derivatives of the magnetic pressure at displaced interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric
open CoilControl SmoothBoundary
open scoped RealInnerProductSpace

/-- Magnetic pressure difference in units of the permeability, inner minus outer. -/
def pressureDifference (X Y : Space → Space) (x : Space) := ‖X x‖^2/2 - ‖Y x‖^2/2

/-- Area-weighted inward derivative of the inner minus outer magnetic pressure.
The extensions are evaluated separately, including on the interface. -/
def normalJump (K N : Map3) (X Y : Space → Space) (q : Plane) : ℝ :=
  faceJac K q * fderiv ℝ (pressureDifference X Y) (K q) (N q)

variable {K N : Map3} {X Y : Space → Space} {U V : Set Space}

private theorem diff_pressure (cx : ContDiffOn ℝ 1 X U) (cy : ContDiffOn ℝ 1 Y V) :
    ContDiffOn ℝ 1 (pressureDifference X Y) (U ∩ V) :=
  (((cx.mono inter_subset_left).norm_sq ℝ).div_const 2).sub
    (((cy.mono inter_subset_right).norm_sq ℝ).div_const 2)

theorem normalJump_continuous (ck : ContDiff ℝ 3 K) (imm : ∀ z, Function.Injective (fderiv ℝ K z))
    (cn : Continuous N) (ou : IsOpen U) (ov : IsOpen V)
    (cx : ContDiffOn ℝ 1 X U) (cy : ContDiffOn ℝ 1 Y V) (sub : range K ⊆ U ∩ V) :
    Continuous (normalJump K N X Y) := by
  have d := (diff_pressure cx cy).continuousOn_fderiv_of_isOpen (ou.inter ov) le_rfl
  exact (moved_jac ck imm).continuous.mul
    ((d.comp_continuous ck.continuous (fun q => sub (mem_range_self q))).clm_apply cn)

theorem normalJump_deriv (ou : IsOpen U) (ov : IsOpen V)
    (cx : ContDiffOn ℝ 1 X U) (cy : ContDiffOn ℝ 1 Y V) (sub : range K ⊆ U ∩ V)
    (N : Map3) (q : Plane) :
    HasDerivAt (fun t : ℝ => faceJac K q * pressureDifference X Y (K q + t • N q))
      (normalJump K N X Y q) 0 := by
  have d := ((diff_pressure cx cy).contDiffAt
    ((ou.inter ov).mem_nhds (sub (mem_range_self q)))).differentiableAt one_ne_zero
  have path : HasDerivAt (fun t : ℝ => K q + t • N q) (N q) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (N q)).const_add (K q)
  have a : DifferentiableAt ℝ (pressureDifference X Y) (K q + (0:ℝ) • N q) := by simpa
  simpa [normalJump] using (a.hasFDerivAt.comp_hasDerivAt 0 path).const_mul (faceJac K q)

theorem moved_jumps {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {S Ω : Set Space} {n : ℕ} {j : Jet S n} {A B D E : Map3} {l : ℝ}
    (v : TraceVacuum l j A B D E) (reg : RegularMove Ψ)
    (mi : ∀ q, Ψ (i.toTestFace.map q) = torusMap v.R v.z q)
    (mo : ∀ q, Ψ (o.toTestFace.map q) = torusMap v.S v.w q)
    {H : Space → Space} (vac : VacuumField Ω H) (sub : S ⊆ Ω) :
    Continuous (normalJump (torusMap v.R v.z) (movedNormal Ψ i) v.F v.G) ∧
    Continuous (normalJump (torusMap v.S v.w) (movedNormal Ψ o) v.G (H+v.correction.Y)) := by
  have ki : ContDiff ℝ 3 (torusMap v.R v.z) := by
    rw [← show movedPoint Ψ i = torusMap v.R v.z from funext mi]
    exact (reg.point_smooth i).of_le (by norm_num)
  have ko : ContDiff ℝ 3 (torusMap v.S v.w) := by
    rw [← show movedPoint Ψ o = torusMap v.S v.w from funext mo]
    exact (reg.point_smooth o).of_le (by norm_num)
  exact ⟨normalJump_continuous ki v.dom.inner.immersion (reg.normal_smooth i).continuous
    v.coreVac.isOpen v.shellVac.isOpen v.coreVac.contDiffOn v.shellVac.contDiffOn v.dom.inside,
    normalJump_continuous ko v.dom.outer.immersion (reg.normal_smooth o).continuous
      v.shellVac.isOpen vac.isOpen v.shellVac.contDiffOn
      ((vac.contDiffOn.of_le (by norm_num)).add v.correction.cy.contDiffOn)
      (fun _ h => ⟨(v.dom.outside h).1,sub (v.dom.outside h).2⟩)⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
