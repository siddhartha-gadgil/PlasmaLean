/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditProducts

/-! # Magnetic transport in the interior -/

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

namespace Audit

variable {D : Set Space} {d : Space → ℝ} {B V : Space → Space}

open Metric
variable {X Q : ShellL2 D} {w : L2box D ℝ} {φ : Space → ℝ}

theorem advect_local (s : WallPath.Side D B) (h : WeakFrozen D B X Q)
    (g : ∀ φ : Space → ℝ, ContDiff ℝ 1 φ → green D X w φ = 0)
    {R : ShellL2 D} (r : ∀ᵐ y ∂volume.restrict D,
      R y = Q y + fderiv ℝ B y (X y) + w y • B y)
    (p : ContDiff ℝ 1 φ) (t : tsupport φ ⊆ interior D) :
    (∫ y in D, advect B X R φ y) = 0 := by
  obtain ⟨Ω,op,sub,hb⟩ := s.ext
  obtain ⟨F,c,_,e⟩ := cut_regular s.cp op sub (by norm_num) hb
  apply ext_inner_left ℝ
  intro a
  let ψ (y : Space) := φ y * ⟪F y,a⟫
  let Z (y : Space) := φ y • a
  have z : ContDiff ℝ 1 Z := p.smul contDiff_const
  have q : ContDiff ℝ 1 ψ := p.mul (c.inner ℝ contDiff_const)
  have i := test_int (mem s.cp (show Continuous (_root_.gradient ψ) from
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (q.continuous_fderiv one_ne_zero))) X
  have j := test_int (mem s.cp q.continuous) w
  have k := test_int (mem s.cp z.continuous) Q
  have l := test_int (field_test s.cp s.md op sub hb z) X
  have m := h Z z ((tsupport_smul_subset_left φ (fun _ => a)).trans t)
  rw [← integral_inner (advect_int s X R p),inner_zero_right]
  refine Eq.trans ?_ (show green D X w ψ + ((∫ y in D, ⟪Q y,Z y⟫) -
    ∫ y in D, ⟪X y,cross (B y) (fieldCurl Z y)⟫) = 0 by rw [g ψ q,m,sub_self,add_zero])
  rw [green,← integral_add i j,← integral_sub k l]
  refine Eq.trans ?_ (integral_add (i.add j) (k.sub l))
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem s.md,r] with y hy ry
  have eq := e y (subset_closure hy)
  dsimp only [Pi.add_apply,Pi.sub_apply,ψ,Z,advect]
  rw [green_test (p.differentiable one_ne_zero y) (c.differentiable one_ne_zero y),
    eq.fderiv_eq,eq.eq_of_nhds,ry,real_inner_comm _ a]
  simp only [inner_add_left,real_inner_smul_left,real_inner_smul_right,Real.inner_apply]
  ring

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
