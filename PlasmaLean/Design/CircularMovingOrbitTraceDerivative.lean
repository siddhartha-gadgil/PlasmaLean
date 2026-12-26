/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSpectralChart
public import PlasmaLean.Design.CircularMovingGraphClassical

/-! # Shape derivative of weak angular trace coefficients -/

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
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {D : X →ₗ[ℝ] (Space → Space)} {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

variable {Ψ : Space ≃ₜ Space} {K : Set Space}

variable {i : CurvedFace} {e : Plane} {v : ℝ → gradientSpace U}
    {work : X → (Space → Space) → ℝ} {d : X} {z : gradientSpace U}
    {C : Set Space} {Y : Space → Space} {y : ℝ → ScalarModes} {y' : ScalarModes}

/-- Along a ray the material weak gradient differentiates to the Eulerian
gradient plus the exact variation of the reference potential. -/
theorem Responds.ray (r : Responds D U B work)
    (sol : ∀ᶠ t in 𝓝 (0 : ℝ), WeakCorrection D U B (t • d) (v t))
    (data : WeakDatum U (work d) z) :
    ∃ w : gradientSpace U, HasDerivAt v w 0 ∧
      w.val =ᵐ[volume.restrict U] fun x => z.val x + gradient (fun p => ⟪B p,D d p⟫) x := by
  obtain ⟨u,c,_,ev,tan⟩ := r
  obtain ⟨a,eq,h⟩ := tan d
  have id := data.unique (show WeakDatum U (work d) a from h)
  subst a
  have dr : HasDerivAt (fun t : ℝ => t • d) d 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const d
  have cv := dr.continuousAt
  rw [ContinuousAt,zero_smul] at cv
  have q : v =ᶠ[𝓝 (0:ℝ)] u ∘ (fun t => t • d) := by
    filter_upwards [sol,cv.eventually ev] with t ht hu
    exact (hu.1 _).mp ht
  have b := (c.differentiableAt one_ne_zero).hasFDerivAt
  rw [← show (0:ℝ) • d = 0 by simp] at b
  refine ⟨_,(b.comp_hasDerivAt 0 dr).congr_of_eventuallyEq q,?_⟩
  filter_upwards [eq] with x hx
  simp only [zero_smul,hx,sub_add_cancel]

theorem trace_deriv_load {w : gradientSpace U} (dv : HasDerivAt v w 0)
    (T : TangentialTrace U (coordinate i e)) (dy : HasDerivAt y y' 0)
    (matchY : ∀ᶠ t in 𝓝 (0:ℝ), ∀ k, realLoad (synthesis 18 (y t)) k = T.coeff k (v t))
    (k : FaceMode) : realLoad (synthesis 18 y') k = T.coeff k w := by
  let A := ((2*π)^2 / R k 0 ^ 18) • (lp.evalCLM ℝ (fun _ : FaceMode => ℝ) 2 k)
  have l (x : ScalarModes) : A x = realLoad (synthesis 18 x) k := by
    rw [realLoad_synthesis (by norm_num)]
    change ((2*π)^2 / R k 0 ^ 18) * x k = (2*π)^2 * (x k / R k 0 ^ 18)
    ring
  have eq : A ∘ y =ᶠ[𝓝 (0:ℝ)] T.coeff k ∘ v := by
    filter_upwards [matchY] with t ht
    exact (l _).trans (ht k)
  rw [← l]
  exact (A.hasFDerivAt.comp_hasDerivAt 0 dy).unique
    (((T.coeff k).hasFDerivAt.comp_hasDerivAt 0 dv).congr_of_eventuallyEq eq)

theorem Responds.angular_derivative (r : Responds D U B work)
    (sol : ∀ᶠ t in 𝓝 (0 : ℝ), WeakCorrection D U B (t • d) (v t))
    (data : WeakDatum U (work d) z) (cy : ContDiff ℝ 1 Y)
    (ey : z.val =ᵐ[volume.restrict U] Y)
    (g : FaceRule i U) (reg : LocalRegular C (interior K) B)
    (inc : range i.toTestFace.map ⊆ C ∩ interior K)
    (cd : ContDiff ℝ 2 (D d))
    (T : TangentialTrace U (coordinate i e)) (dy : HasDerivAt y y' 0)
    (matchY : ∀ᶠ t in 𝓝 (0:ℝ), ∀ k, realLoad (synthesis 18 (y t)) k = T.coeff k (v t)) :
    synthesis 18 y' = tangentValue i e (Y + gradient (fun p => ⟪B p,D d p⟫)) := by
  obtain ⟨w,dw,eq⟩ := r.ray sol data
  obtain ⟨O,op,s,c⟩ := reg
  obtain ⟨A,ca,_,m⟩ := cut_regular i.emb.periodicTorus.isCompact_range_torusMap
    op (inc.trans s) le_rfl c
  let Ω := interior {x | A x = B x}
  have sub : range i.toTestFace.map ⊆ Ω := fun _ p => mem_interior_iff_mem_nhds.mpr (m _ p)
  let f := fun p => ⟪A p,D d p⟫
  have cf : ContDiff ℝ 2 f := ca.inner ℝ cd
  obtain ⟨cg,curl⟩ := gradient_test cf
  have a (x) (p : x ∈ Ω) : gradient f x = gradient (fun y => ⟪B y,D d y⟫) x := by
    have u : A =ᶠ[𝓝 x] B := mem_interior_iff_mem_nhds.mp p
    have b : f =ᶠ[𝓝 x] (fun y => ⟪B y,D d y⟫) := u.mono (fun _ h => by simp [f,h])
    exact b.gradient_eq
  have b : ∀ᵐ x ∂volume.restrict U, x ∈ Ω → w.val x = (Y + gradient f) x := by
    filter_upwards [eq,ey] with x e₁ e₂ p
    rw [e₁,e₂,Pi.add_apply,a x p]
  have c0 (x) (p : x ∈ interior U ∩ Ω) : fieldCurl (Y + gradient f) x = 0 := by
    have e₁ : fieldCurl Y x = 0 := rep_curl cy ey (subset_closure p.1)
    have e₂ : fieldCurl (gradient f) x = 0 := curl x
    have id (A : Space → Space) : fieldCurl A x = curlCLM (fderiv ℝ A x) := by
      rw [fieldCurl,Forms.curlOp_eq_curl]
      rfl
    rw [id,fderiv_add (cy.differentiable one_ne_zero _) (cg.differentiable one_ne_zero _),
      map_add,← id,← id,e₁,e₂,add_zero]
  have l : synthesis 18 y' = tangentValue i e (Y + gradient f) := by
    apply realLoad_unique (synthesis_continuous (by norm_num) _) (synthesis_periodic _)
      (tangentValue_cont (cy.add cg).continuous) tangentValue_periodic
    exact funext fun k => (trace_deriv_load dw T dy matchY k).trans
      (g.coeff isOpen_interior sub (cy.add cg) b c0 T k)
  rw [l]
  funext q
  rw [tangentValue,tangentValue,Pi.add_apply,Pi.add_apply,a _ (sub (mem_range_self q))]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
