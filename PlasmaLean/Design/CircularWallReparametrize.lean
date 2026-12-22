/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClockReference

/-! # Transferring a first derivative bound by angular reflection -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


namespace ClockFace
variable {R z : ℝ → ℝ → ℝ}

def reflected (R z : ℝ → ℝ → ℝ) (p : Plane) := torusMap R z (-p.1,p.2)

theorem reflected_range (R z : ℝ → ℝ → ℝ) :
    range (reflected R z) = range (torusMap R z) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p,rfl⟩
    exact ⟨_,rfl⟩
  · rintro _ ⟨⟨x,t⟩,rfl⟩
    exact ⟨(-x,t),by simp [reflected]⟩

theorem reflected_periods (emb : EmbeddedTorus R z) :
    Function.Periodic (reflected R z) ((2*π,0):Plane) ∧
    Function.Periodic (reflected R z) ((0,2*π):Plane) := by
  have h : Function.Periodic (torusMap R z) ((2*π,0):Plane) := emb.periodicTorus.torusMap_add_θ
  constructor
  · intro p
    simpa [reflected,sub_eq_add_neg,add_comm] using h.sub_eq (-p.1,p.2)
  · intro p
    simpa [reflected] using emb.periodicTorus.torusMap_add_φ (-p.1,p.2)

theorem reflected_smooth (an : AnalyticOnNhd ℝ (torusMap R z) univ) :
    ContDiff ℝ 1 (reflected R z) :=
  an.contDiff.comp (contDiff_fst.neg.prodMk contDiff_snd)

theorem reparametrize (i : ClockFace) {V : Set Space} {δ : ℝ}
    (pos : ∀ a u, 0 < i.R a u) (vac : VacuumField V i.Y) (sub : range i.toTestFace.map ⊆ V)
    (emb : EmbeddedTorus R z)
    (mv : C1Move (sweptMap i.Y i.sectionCurve (2*π*i.ω) 0) (torusMap R z) δ) :
    C1Move i.toTestFace.map (reflected R z) δ := by
  let A : Plane →L[ℝ] Plane :=
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let S := sweptMap i.Y i.sectionCurve (2*π*i.ω) 0
  have e : S ∘ A = i.toTestFace.map := by
    funext p
    change S (-p.1,p.2) = _
    unfold S
    rw [i.clock_reference_eq pos vac sub,neg_neg]
  have ds : Differentiable ℝ S :=
    (i.clock_reference pos vac sub).2.2.2.2.2.1.contDiff.differentiable one_ne_zero
  have dt := emb.toPeriodicC2Torus.contDiff_torusMap.differentiable (by norm_num)
  rw [← e]
  change C1Move (S ∘ A) (torusMap R z ∘ A) δ
  intro q
  obtain ⟨u,v⟩ := mv (A q)
  refine ⟨u,?_⟩
  rw [fderiv_comp q (dt _) A.differentiableAt,fderiv_comp q (ds _) A.differentiableAt,
    A.hasFDerivAt.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans v)
  intro p
  have b := (fderiv ℝ (torusMap R z) (A q)-fderiv ℝ S (A q)).le_opNorm (A p)
  have norm : ‖A p‖ = ‖p‖ := by change ‖(-p.1,p.2)‖ = _; simp [Prod.norm_def]
  rw [norm] at b
  exact b.trans (mul_le_mul_of_nonneg_right v (norm_nonneg _))

end ClockFace
end PlasmaLean.Circular.Construction.Flow.Persist
