/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphIdealMoved

/-! # Compact frozen-in exterior lift of an actual outer normal displacement -/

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
open AmbientShift
open Stress Fields.QSRank

variable {Ψ : Space ≃ₜ Space} {K : Set Space} {n : ℕ} {j : Jet K n}
    {A B D E : Map3} {l : ℝ} {H W F : Space → Space} {k : Label}

/-- A compact extension of the exterior trace supplies an admissible finite-energy
field. No behavior at infinity of the displacement itself is required. -/
theorem frozen_exterior_test {o : CurvedFace}
    (v : TraceVacuum l j A B D E) (reg : RegularMove Ψ)
    (oo : o.Outward (core o.R o.z)) (axis : circle 0 ∈ core o.R o.z)
    (co : IsCompact (closure (core o.R o.z)))
    (mo : ∀ q, Ψ (o.toTestFace.map q) = Forms.torusMap v.S v.w q)
    (eo : Ψ '' core o.R o.z = core v.S v.w)
    (cf : ContDiff ℝ 1 F) (kf : HasCompactSupport F)
    (trace : ∀ q, F (Forms.torusMap v.S v.w q) = (H+v.correction.Y) (Forms.torusMap v.S v.w q))
    (tan : ∀ q, ⟪F (movedPoint Ψ o q),movedNormal Ψ o q⟫ = 0)
    (cw : ContDiff ℝ 1 W)
    (po : ∀ q, ⟪W (Forms.torusMap v.S v.w q),movedNormal Ψ o q⟫ = k q) :
    ExteriorTest v H k (frozen W F) := by
  have ca : ContDiff ℝ 1 (fun y => cross (W y) (F y)) :=
    (crossBilinear.contDiff.comp cw).clm_apply cf
  have ka : HasCompactSupport (fun y => cross (W y) (F y)) := by
    apply kf.mono
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    change F x = 0 at hx
    change crossBilinear (W x) (F x) = 0
    rw [hx,map_zero]
  have cc : Continuous (frozen W F) := by
    have da := ca.continuous_fderiv one_ne_zero
    unfold frozen fieldCurl curlOp
    fun_prop
  have kc : HasCompactSupport (frozen W F) := by
    apply (ka.fderiv ℝ).mono
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    simp [frozen,fieldCurl,hx,curlOp]
  refine ⟨(cc.memLp_of_hasCompactSupport kc).restrict _,?_⟩
  intro u cu _
  obtain ⟨c,d⟩ := frozen_div cw cf cu
  have ks : HasCompactSupport (fun y => cross (cross (W y) (F y)) (gradient u y)) := by
    apply ka.mono
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    change cross (W x) (F x) = 0 at hx
    change crossBilinear (cross (W x) (F x)) _ = 0
    rw [hx,map_zero]
    rfl
  have op : IsOpen (core o.R o.z) :=
    o.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have ga := reg.div_change op.measurableSet.compl c
  rw [image_compl_eq Ψ.bijective,eo,exterior_gauss o oo axis co
    (flux_divergence (reg.smooth.of_le (by norm_num)) reg.invert c).1 (fluxPull_compact Ψ ks)] at ga
  have ko : movedPoint Ψ o = Forms.torusMap v.S v.w := funext mo
  rw [d,ga]
  refine (reg.frozen_flux o cw cf tan (g := k) (by rwa [ko]) cu).trans ?_
  simp only [ko,trace]

/-- The actual exterior trace is tangent by its incident jet identity.
Cutting off a local vacuum representative gives a test for any matching lift. -/
theorem exterior_frozen {i o : CurvedFace} {U Z Ω P : Set Space} {μ p q : ℝ}
    (v : TraceVacuum l j A B D E) (reg : RegularMove Ψ)
    (ref : ReferenceStack i o l μ p q U Z Ω) (axis : circle 0 ∈ core i.R i.z)
    (mo : ∀ q, Ψ (o.toTestFace.map q) = Forms.torusMap v.S v.w q)
    (eo : Ψ '' core o.R o.z = core v.S v.w)
    (vac : VacuumField P H) (sub : K ⊆ P) (ej : j = jet K n H)
    (cw : ContDiff ℝ 1 W)
    (po : ∀ q, ⟪W (Forms.torusMap v.S v.w q),movedNormal Ψ o q⟫ = k q) :
    ∃ Z, ExteriorTest v H k Z := by
  have inc : range (Forms.torusMap v.S v.w) ⊆ P := fun _ h => sub (v.dom.outside h).2
  have c : ContDiffOn ℝ 1 (H+v.correction.Y) P :=
    (vac.contDiffOn.of_le (by norm_num)).add v.correction.cy.contDiffOn
  obtain ⟨F,cf,kf,e,_⟩ := frozen_extension
    v.dom.outer.periodicTorus.isCompact_range_torusMap vac.isOpen inc (by norm_num) c
  have tr (z) := e (mem_range_self z)
  refine ⟨_, frozen_exterior_test v reg ref.oo (ref.nest (subset_closure axis)) ref.dom.co
    mo eo cf kf tr ?_ cw po⟩
  intro z
  have x := v.trace₄ z
  have ev (y : ↥K) : jetValue j y = H y := by rw [ej,jetValue_vacuum vac sub]
  rw [ev] at x
  rw [show movedPoint Ψ o = Forms.torusMap v.S v.w from funext mo,tr,Pi.add_apply,x]
  exact reg.tangent_perp o mo z (v.tangent₄ z)

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
