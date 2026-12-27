/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphIncidentClassical
public import PlasmaLean.Design.CircularMovingGraphIncidentLoad
public import PlasmaLean.Design.CircularMovingGraphHarmonicShape

/-! # Harmonic realization of the exterior Neumann correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth


open ShapeDerivative

variable {K : Set Space} {I : Space → Space}

theorem incident_harmonic (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K) (vac : VacuumField (interior K) I)
    {w : gradientSpace (core o.R o.z)ᶜ}
    (hw : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        (∫ x in (core o.R o.z)ᶜ, ⟪w.val x,gradient φ x⟫) =
          -(∫ q, SmoothBoundary.flux o I q * φ (o.toTestFace.map q) ∂cellMeasure)) :
    ∃ a : HarmonicSide (core o.R o.z)ᶜ, ContDiff ℝ 19 a.Y ∧
      MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ) ∧
      a.Y =ᵐ[volume.restrict (core o.R o.z)ᶜ] w.val ∧
      ∀ q, ∃ y, fderiv ℝ o.toTestFace.map q y = (I + a.Y) (o.toTestFace.map q) := by
  obtain ⟨W,cW,eW⟩ := incident_classical i o oi oo co nest inside vac hw
  obtain ⟨work,r⟩ := incident_regular 1 le_rfl o oo co inside vac hw
  obtain ⟨R,pR,bnd⟩ := co.isBounded.subset_ball_lt 0 0
  have far : {x : Space | R < ‖x‖} ⊆ (core o.R o.z)ᶜ := by
    intro x h m
    exact (not_lt.mpr (le_of_lt (show R < ‖x‖ from h)))
      (by simpa [Metric.mem_ball] using bnd (subset_closure m))
  have mu := (core_measurable o).compl
  obtain ⟨a,ha⟩ := harmonic_side_exact mu r (cW.of_le (by norm_num)) eW.symm
    (exterior_closed o oo) (exterior_patch o oo (cW.of_le (by norm_num))) (.inr ⟨R,pR,far⟩)
  have ea : a.Y =ᵐ[volume.restrict (core o.R o.z)ᶜ] w.val := by rw [ha]; exact eW
  refine ⟨a,by rw [ha]; exact cW,(Lp.memLp w.val).ae_eq ea.symm,ea,?_⟩
  have axis : circle 0 ∈ core o.R o.z := by
    obtain ⟨δ,pδ,j⟩ := oo
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(j _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  have ro : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq oo]
    exact subset_union_right
  obtain ⟨V,cv,_,eq⟩ := cut_regular co isOpen_interior inside le_rfl vac.contDiffOn
  have e : SmoothBoundary.flux o I = SmoothBoundary.flux o V := by
    funext q
    unfold SmoothBoundary.flux
    rw [(eq _ (ro (mem_range_self q))).self_of_nhds]
  have ci : Continuous (SmoothBoundary.flux o I) := by rw [e]; exact flux_cont o cv.continuous
  have cy := flux_cont o a.cy.continuous
  have z : SmoothBoundary.flux o I + SmoothBoundary.flux o a.Y = 0 := by
    have pi := flux_periodic o I
    have py := flux_periodic o a.Y
    apply face_tests (i := o) (ci.add cy) _ isClosed_empty (by simp)
    · intro φ c k _
      have u : ContDiff ℝ 1 φ := c.of_le (by norm_num)
      have t := u.continuous.comp (show Continuous o.toTestFace.map from o.ak.continuous)
      simp only [Pi.add_apply,mul_add]
      rw [integral_add (f := fun q => φ (o.toTestFace.map q) * SmoothBoundary.flux o I q)
        (g := fun q => φ (o.toTestFace.map q) * SmoothBoundary.flux o a.Y q)
        (cell_integrable (t.mul ci)) (cell_integrable (t.mul cy))]
      have b : (∫ q, φ (o.toTestFace.map q) * SmoothBoundary.flux o a.Y q ∂cellMeasure) =
          ∫ x in (core o.R o.z)ᶜ, ⟪w.val x,gradient φ x⟫ := by
        refine Eq.trans ?_ ((exterior_gauss o oo axis co
          (show ContDiff ℝ 1 (φ • a.Y) from u.smul a.cy) k.smul_right).symm.trans ?_)
        · apply integral_congr_ae
          filter_upwards with q
          change _ = o.area q * ⟪φ (o.toTestFace.map q) • a.Y (o.toTestFace.map q),o.N q⟫
          rw [SmoothBoundary.flux,real_inner_smul_left]
          ring
        · apply integral_congr_ae
          filter_upwards [ea,ae_restrict_mem mu] with x ex hx
          change fieldDiv (fun y => φ y • a.Y y) x = _
          rw [fieldDiv_smul (u.differentiable one_ne_zero x) (a.cy.differentiable one_ne_zero x),
            QSRank.along,a.harm x hx,mul_zero,add_zero,← ex,real_inner_comm,inner_gradient_left]
      rw [b,hw φ c k,add_neg_eq_zero]
      apply integral_congr_ae
      filter_upwards with q using mul_comm _ _
    · exact ⟨fun x y => by simp [pi.first,py.first],fun x y => by simp [pi.second,py.second]⟩
  intro q
  apply SmoothBoundary.tangent_of_normal_zero o q
  have v := congrFun z q
  simp only [Pi.add_apply,Pi.zero_apply,SmoothBoundary.flux,← mul_add] at v
  rw [Pi.add_apply,inner_add_left]
  exact (mul_eq_zero.mp v).resolve_left (jac_positive o.toClockFace q).ne'

/-- A finite energy harmonic correction exists for every vacuum incident.
Its normal condition holds both weakly and pointwise. -/
theorem incident_harmonic_exists (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K) (vac : VacuumField (interior K) I) :
    ∃ a : HarmonicSide (core o.R o.z)ᶜ, ContDiff ℝ 19 a.Y ∧
      MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ) ∧
      NoFlux (core o.R o.z)ᶜ (interior K) (I + a.Y) ∧
      ∀ q, ∃ y, fderiv ℝ o.toTestFace.map q y = (I + a.Y) (o.toTestFace.map q) := by
  obtain ⟨w,hw,_⟩ := incident_neumann o oo co inside vac
  obtain ⟨a,c,m,e,t⟩ := incident_harmonic i o oi oo co nest inside vac hw
  refine ⟨a,c,m,?_,t⟩
  intro φ cφ kφ s
  refine Eq.trans (integral_congr_ae ?_) (incident_no_flux o oo co inside vac hw φ cφ kφ s)
  filter_upwards [e] with x hx
  simp only [Pi.add_apply,hx]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
