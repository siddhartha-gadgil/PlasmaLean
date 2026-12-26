/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackLongitudeDecayRegular
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # A normalized exterior harmonic potential for the sheet field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace



open CoilControl
open scoped RealInnerProductSpace

open PhaseData



open Metric


open SmoothBoundary

theorem exterior_normalized (i : CurvedFace) {Ω : Set Space} {B : Space → Space}
    (out : i.Outward (core i.R i.z)) (cp : IsCompact (closure (core i.R i.z)))
    (vac : VacuumField Ω B) (sub : (core i.R i.z)ᶜ ⊆ Ω)
    (pos : ∀ a u, 0 < i.R a u)
    (thin : ∀ x ∈ closure (core i.R i.z), infDist x mirrorAxis < 1)
    (zero : poloidalPeriod B i.R i.z 0 = 0)
    {R C : ℝ} (dec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ)) :
    ∃ a : HarmonicSide (core i.R i.z)ᶜ, EqOn a.Y B (core i.R i.z)ᶜ ∧
      MemLp a.Y 2 volume := by
  obtain ⟨U,h,ou,su,uo,ch,dh,_⟩ := i.exterior_exact out vac sub pos thin zero
  let D := core i.R i.z
  have op : IsOpen D :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  obtain ⟨m,bound⟩ := cp.exists_bound_of_continuousOn continuousOn_id
  let r := max (max m R) 1
  let c := |C| + 1
  have pr : 0 < r := zero_lt_one.trans_le (le_max_right _ _)
  have pc : 0 < c := by unfold c; positivity
  have far {x : Space} (hx : r < ‖x‖) : x ∈ Dᶜ :=
    fun h => ((le_max_left m R).trans (le_max_left _ _)).trans_lt hx |>.not_ge
      (bound x (subset_closure h))
  have bd (x : Space) (hx : r < ‖x‖) : ‖B x‖ ≤ c / ‖x‖^2 :=
    (dec x (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hx)).trans
      (ExteriorDecay.quadratic ((le_max_right _ _).trans hx.le))
  obtain ⟨l,lim⟩ := ExteriorDecay.at_infinity pr pc (fun x hx => dh x (su (far hx))) bd
  obtain ⟨u,cu,eu⟩ := ExteriorDecay.extend op.isClosed_compl ou su
    (((ch.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))).sub (contDiffOn_const (c := l)))
  obtain ⟨Y,cy,ey⟩ := ExteriorDecay.extend op.isClosed_compl vac.isOpen sub
    (vac.contDiffOn.of_le (by norm_num))
  have cl : Tendsto u (cocompact Space) (𝓝 0) := by
    have t : Tendsto (fun x => h x - l) (cocompact Space) (𝓝 0) :=
      by simpa using lim.sub_const l
    apply t.congr'
    filter_upwards [cp.compl_mem_cocompact] with x hx
    exact (eu x (fun hy => hx (subset_closure hy))).self_of_nhds.symm
  have gr (x) (hx : x ∈ Dᶜ) (v : Space) : fderiv ℝ u x v = ⟪Y x,v⟫ := by
    have d : HasFDerivAt u (innerSL ℝ (B x)) x :=
      ((dh x (su hx)).sub_const l).congr_of_eventuallyEq (eu x hx)
    rw [d.fderiv,(ey x hx).self_of_nhds]
    rfl
  have div (x) (hx : x ∈ Dᶜ) : fieldDiv Y x = 0 := by
    rw [fieldDiv,(ey x hx).fderiv_eq]
    exact vac.div_eq_zero x (sub hx)
  refine ⟨⟨u,Y,cu,cy,cl,gr,div⟩,fun x hx => (ey x hx).self_of_nhds,?_⟩
  apply ExteriorDecay.square_integrable (R := r) cy.continuous pc
  intro x hx
  rw [(ey x (far hx)).self_of_nhds]
  exact bd x hx

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
