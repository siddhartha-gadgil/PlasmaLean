/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewResponseFinite

/-! # L² test representation of the moving boundary pairing -/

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

namespace Response

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

def kernel (v : TraceVacuum l j A B G F) (H Z : Space → Space) (t : Plane) : ℝ :=
  ⟪faceJac (torusMap v.S v.w) t • (H+v.correction.Y) (torusMap v.S v.w t),
   Z (torusMap v.S v.w t)⟫

include u in
theorem kernel_cont {Z : Space → Space} (c : ClosedTest (closure (Exterior v W)) Z) :
    Continuous (kernel v H Z) := by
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
  exact (cj.smul (cy.comp_continuous ck.continuous
    (fun z => sub (v.dom.outside (mem_range_self z)).2))).inner
    (cz.continuousOn.comp_continuous ck.continuous (fun z => s (inc (mem_range_self z))))

theorem surface_ae {f : Label} (c : Continuous f) : surface c =ᵐ[cellMeasure] f :=
  MemLp.coeFn_toLp _

theorem face_pair {Z : Space → Space} (c : ClosedTest (closure (Exterior v W)) Z)
    {f : Label} {g : Surface} (h : g =ᵐ[cellMeasure] f) :
    facePair (torusMap v.S v.w) (H+v.correction.Y) f Z = ⟪surface (kernel_cont u c),g⟫ := by
  rw [facePair,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [surface_ae (kernel_cont u c),h] with x hx e
  rw [hx,e]
  simp [kernel,real_inner_comm]

end Response
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
