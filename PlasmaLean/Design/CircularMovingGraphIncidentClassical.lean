/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphIncidentGreen
public import PlasmaLean.Design.CircularMovingGraphNormalOrder
public import PlasmaLean.Design.CircularMovingGraphJetOrder
public import PlasmaLean.Design.CircularMovingGraphIndicatorPower
public import PlasmaLean.Design.CircularMovingGraphRecoverGreenOrder

/-! # Classical exterior Neumann corrections through order nineteen -/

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

theorem incident_classical (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K) (vac : VacuumField (interior K) I)
    {w : gradientSpace (core o.R o.z)ᶜ}
    (hw : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        (∫ x in (core o.R o.z)ᶜ, ⟪w.val x,gradient φ x⟫) =
          -(∫ q, SmoothBoundary.flux o I q * φ (o.toTestFace.map q) ∂cellMeasure)) :
    ∃ W : Space → Space, ContDiff ℝ 19 W ∧ W =ᵐ[volume.restrict (core o.R o.z)ᶜ] w.val := by
  have mu := (core_measurable o).compl
  have coord (j : Fin 3) : ∃ W : Space → ℝ, ContDiff ℝ 19 W ∧
      W =ᵐ[volume.restrict (core o.R o.z)ᶜ] fun x => w.val x j := by
    obtain ⟨a,b,ca,cb,pa,pb,green⟩ := incident_green_data 61 (by norm_num) i o oi oo co nest
      inside vac hw (EuclideanSpace.single j 1)
    obtain ⟨u,cu,ku,_,eu⟩ := o.normal_trace_order (by norm_num : 1 ≤ 61) ca cb pa pb
      isClosed_empty (empty_disjoint _)
    obtain ⟨d,cd,kd,_,ed⟩ := o.signed_defining_order (by norm_num : 1 ≤ 61)
      isClosed_empty (empty_disjoint _)
    obtain ⟨v,g,cv,cg,ev,lv⟩ := GraphJet.correct_order 20 19 cu cd
    have kv : HasCompactSupport v := by
      refine (ku.union kd).of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_
        ((isClosed_tsupport u).union (isClosed_tsupport d)))
      intro x hx
      by_contra h
      obtain ⟨a0,d0⟩ := not_or.mp h
      exact hx ((ev x (image_eq_zero_of_notMem_tsupport d0)).1.trans
        (image_eq_zero_of_notMem_tsupport a0))
    have e := green v (cv.of_le (by norm_num)) kv
      (fun q => (ev _ (ed q).1).1.trans (eu q).1)
      (fun q => by rw [(ev _ (ed q).1).2,(eu q).2])
    have m : MemLp ((core o.R o.z)ᶜ.indicator (fun x => w.val x j)) 2 volume := by
      apply (memLp_indicator_iff_restrict mu.nullMeasurableSet).mpr
      exact (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp w.val
    have ext : ContDiff ℝ (19 : ℕ) ((core o.R o.z)ᶜ.indicator (GraphJet.lap v)) := by
      apply indicator_power 19 (cd.of_le (by norm_num))
        (GraphJet.lap_reg (cv.of_le (by norm_num))) cg
      intro x hx
      obtain ⟨q,rfl⟩ := frontier_exterior oo hx
      exact ⟨(ed q).1,lv _ (by rw [(ed q).2,o.unit])⟩
    refine recover_green_order (n := 19) mu (m.locallyIntegrable (by norm_num))
      (cv.of_le (by norm_num)) kv ext ?_ (by simpa using e)
    have kg : HasCompactSupport (gradient v) := by
      refine (kv.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
      intro x hx he
      exact hx (by simp [_root_.gradient,he])
    refine (kg.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx he
    exact hx (by simp [indicator,fieldDiv,divOp,he])
  choose W c e using coord
  refine ⟨fun x => WithLp.toLp 2 (fun j => W j x),(contDiff_piLp 2).mpr c,?_⟩
  filter_upwards [ae_all_iff.mpr e] with x hx
  ext j
  exact hx j

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
