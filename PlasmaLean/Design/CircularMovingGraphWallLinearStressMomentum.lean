/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressDivergence

/-! # Testing momentum and pressure in a smooth spatial state -/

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

namespace Stress
open Audit


variable {D : Set Space} {B Z V : Space → Space} {μ τ ρ : ℝ}
variable {Q w : ShellL2 D} {d : L2box D ℝ}

/-- A choice of C¹ representatives on the region. The actual stored fields
are only L² equivalence classes. -/
structure Regular (Q : ShellL2 D) (d : L2box D ℝ) where
  q : Space → Space
  div : Space → ℝ
  magnetic : ContDiff ℝ 1 q
  smooth : ContDiff ℝ 1 div
  read : (Q : Space → Space) =ᵐ[volume.restrict D] q
  strain : (d : Space → ℝ) =ᵐ[volume.restrict D] div

/-- The force density equals the negative of the represented body load.
Along a solution the latter represents minus the physical acceleration. -/
def Momentum (B : Space → Space) (A : Regular Q d) (w : ShellL2 D) (μ τ ρ : ℝ) :=
  ∀ᵐ x ∂volume.restrict D, force B A.q A.div μ τ x + ρ • w x = 0

/-- Smooth representatives of the background field preserve the frozen flux
and match the actual field even on the boundary. -/
structure Extension (D : Set Space) (B Z : Space → Space) : Prop where
  smooth : ContDiff ℝ 1 Z
  eq : EqOn Z B (closure D)
  frozen : ∀ V, EqOn (GraphMetric.frozen V Z) (GraphMetric.frozen V B) (closure D)

theorem extend (s : WallPath.Side D B) : ∃ Z, Extension D B Z := by
  obtain ⟨Ω,o,h,c⟩ := s.ext
  obtain ⟨Z,a,_,e,b⟩ := frozen_extension s.cp o h (by norm_num) c
  exact ⟨Z,a,e,b⟩

/-- The integrated defect is the force plus the represented mass term. -/
def defect (B : Space → Space) (A : Regular Q d) (w : ShellL2 D) (μ τ ρ : ℝ)
    (x : Space) := force B A.q A.div μ τ x + ρ • w x

theorem defect_mem (s : WallPath.Side D B) (A : Regular Q d) (w : ShellL2 D) (μ τ ρ : ℝ) :
    MemLp (defect B A w μ τ ρ) 2 (volume.restrict D) := by
  obtain ⟨Z,e⟩ := extend s
  refine ((mem s.cp (force_cont (μ := μ) (τ := τ) e.smooth.continuous A.magnetic A.smooth)).add
    ((Lp.memLp w).const_smul ρ)).ae_eq ?_
  filter_upwards [ae_restrict_mem s.md] with x hx
  simp [defect,force,e.eq (subset_closure hx)]

def weakWork (B : Space → Space) (Q : ShellL2 D) (d : L2box D ℝ) (w : ShellL2 D) (μ τ ρ : ℝ)
    (V : Space → Space) :=
  magnetic D B Q μ V + τ*(∫ x in D, ⟪d x,fieldDiv V x⟫) - ρ*(∫ x in D, ⟪w x,V x⟫)

theorem testing (s : WallPath.Side D B) (e : Extension D B Z) (A : Regular Q d)
    (w : ShellL2 D) (μ τ ρ : ℝ) (c : ContDiff ℝ 1 V) :
    weakWork B Q d w μ τ ρ V =
      (∫ x in D, fieldDiv (workField Z A.q A.div μ τ V) x) -
        ∫ x in D, ⟪defect B A w μ τ ρ x,V x⟫ := by
  have v := mem s.cp c.continuous
  have a := (inner_int (Lp.memLp Q) (WallPath.Nonlinear.frozen_mem s c)).const_mul μ⁻¹
  have b := (inner_int (Lp.memLp d) (mem s.cp (continuous_fieldDiv c))).const_mul τ
  have t := (inner_int (Lp.memLp w) v).const_mul ρ
  have p : IntegrableOn (fieldDiv (workField Z A.q A.div μ τ V)) D :=
    ((continuous_fieldDiv (work_cont (μ := μ) (τ := τ) e.smooth A.magnetic
    A.smooth c)).continuousOn.integrableOn_compact s.cp).mono_set (subset_closure (s := D))
  unfold weakWork magnetic
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul]
  erw [← integral_add a b,← integral_sub (a.add b) t,
    ← integral_sub p (inner_int (defect_mem s A w μ τ ρ) v)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem s.md,A.read,A.strain] with x hx hq hd
  simp only [Pi.add_apply,hq,hd,work_rate e.smooth A.magnetic A.smooth c,
    e.frozen V (subset_closure hx),defect,force,e.eq (subset_closure hx),inner_add_left,
    real_inner_smul_left]
  ring

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
