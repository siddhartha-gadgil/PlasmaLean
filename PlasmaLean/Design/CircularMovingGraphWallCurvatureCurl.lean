/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallCurvatureBase
public import PlasmaLean.Design.CircularMovingCrossGauss

/-! # Curvature control by tangential derivatives of the physical traces -/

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


private theorem close_curl {B : Space → Space} {U D : Set Space}
    (op : IsOpen U) (sub : closure D ⊆ U) (cb : ContDiffOn ℝ 1 B U)
    (zero : ∀ x ∈ D, fieldCurl B x = 0) : ∀ x ∈ closure D, fieldCurl B x = 0 := by
  have c : ContinuousOn (fieldCurl B) (closure D) := by
    have e : fieldCurl B = curlCLM ∘ fderiv ℝ B := by
      funext x
      rw [fieldCurl,Forms.curlOp_eq_curl]
      rfl
    rw [e]
    exact curlCLM.continuous.comp_continuousOn
      ((cb.continuousOn_fderiv_of_isOpen op le_rfl).mono sub)
  have z : EqOn (fieldCurl B) 0 D := fun x hx => zero x hx
  exact fun _ hx => z.of_subset_closure c continuousOn_const subset_closure Subset.rfl hx

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {S Ω : Set Space} {n : ℕ} {j : Jet S n} {A B D E : Map3} {l : ℝ}

theorem trace_curls (v : TraceVacuum l j A B D E)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (mi : ∀ q, Ψ (i.toTestFace.map q) = torusMap v.R v.z q)
    (mo : ∀ q, Ψ (o.toTestFace.map q) = torusMap v.S v.w q)
    (ei : Ψ '' core i.R i.z = core v.R v.z) (eo : Ψ '' core o.R o.z = core v.S v.w)
    {H : Space → Space} (vac : VacuumField Ω H) (sub : S ⊆ Ω) :
    (∀ q, fieldCurl v.F (torusMap v.R v.z q) = 0) ∧
    (∀ q, fieldCurl v.G (torusMap v.R v.z q) = 0) ∧
    (∀ q, fieldCurl v.G (torusMap v.S v.w q) = 0) ∧
    (∀ q, fieldCurl (H+v.correction.Y) (torusMap v.S v.w q) = 0) := by
  have shell : closure (core v.S v.w \ closure (core v.R v.z)) =
      closure (core v.S v.w) \ core v.R v.z := by
    rw [← ei,← eo,← Ψ.image_closure,← Ψ.image_closure,← image_sdiff Ψ.injective,
      ← image_sdiff Ψ.injective,← Ψ.image_closure]
    exact congrArg (fun s => Ψ '' s) (i.closure_annulus o oi nest)
  have ext : closure (interior (core v.S v.w)ᶜ) = (core v.S v.w)ᶜ := by
    rw [← eo,← image_compl_eq Ψ.bijective,← Ψ.image_interior,← Ψ.image_closure,
      exterior_closed o oo]
  have fi (q) : torusMap v.R v.z q ∈ closure (core v.R v.z) \ core v.R v.z := by
    rw [← mi,← ei,← Ψ.image_closure,← image_sdiff Ψ.injective,i.closure_core_eq oi]
    exact ⟨_,⟨Or.inr (mem_range_self q),disjoint_left.mp i.core_off.symm (mem_range_self q)⟩,rfl⟩
  have fo (q) : torusMap v.S v.w q ∈ closure (core v.S v.w) \ core v.S v.w := by
    rw [← mo,← eo,← Ψ.image_closure,← image_sdiff Ψ.injective,o.closure_core_eq oo]
    exact ⟨_,⟨Or.inr (mem_range_self q),disjoint_left.mp o.core_off.symm (mem_range_self q)⟩,rfl⟩
  have g := close_curl v.shellVac.isOpen (shell.subset.trans v.dom.middle)
    v.shellVac.contDiffOn v.shellVac.curl_eq_zero
  rw [shell] at g
  refine ⟨fun q => close_curl v.coreVac.isOpen v.dom.first v.coreVac.contDiffOn
    v.coreVac.curl_eq_zero _ (fi q).1,
    fun q => g _ ⟨subset_closure (v.nested (fi q).1),(fi q).2⟩,
    fun q => g _ ⟨(fo q).1,fun m => (fo q).2 (v.dom.nested m)⟩,?_⟩
  intro q
  have hx := sub (v.dom.outside (mem_range_self q)).2
  have y := close_curl isOpen_univ (subset_univ _) v.correction.cy.contDiffOn
    (fun _ h => v.correction.curl_interior h)
  rw [ext] at y
  have d := (vac.contDiffOn.contDiffAt (vac.isOpen.mem_nhds hx)).differentiableAt (by norm_num)
  rw [fieldCurl,fderiv_add d (v.correction.cy.differentiable one_ne_zero _),
    Forms.curlOp_eq_curl]
  have a := vac.curl_eq_zero _ hx
  have b := y _ (fo q).2
  rw [fieldCurl,Forms.curlOp_eq_curl] at a b
  exact (map_add curlCLM _ _).trans (by rw [show curlCLM _ = 0 from a,zero_add]; exact b)

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
