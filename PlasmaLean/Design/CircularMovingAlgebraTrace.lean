/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPairingProduct

/-! # Vector traces from scalar function algebras on the angular torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields MeasureTheory Real Forms Construction.Flow
open CoilControl SmoothBoundary Real
open scoped RealInnerProductSpace




/-- Bounded multiplicative evaluations representing an algebra by periodic functions. -/
structure ScalarTrace (A : Type*) [NormedCommRing A] [NormedAlgebra ℝ A] where
  eval : AnglePoint → A →L[ℝ] ℝ
  mul : ∀ q f g, eval q (f*g) = eval q f * eval q g
  one : ∀ q, eval q 1 = 1
  faithful : ∀ f, (∀ q, eval q f = 0) → f = 0
  continuous : ∀ f, Continuous (fun q => eval q f)
  periodic : ∀ f, SmoothBoundary.Periodic (fun q => eval q f)

namespace ScalarTrace

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] (a : ScalarTrace A)

def field (q : AnglePoint) : (Fin 3 → A) →L[ℝ] Space :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j => (a.eval q).comp (ContinuousLinearMap.proj j)))

def dot (A : Type*) [NormedCommRing A] [NormedAlgebra ℝ A] :
    (Fin 3 → A) →L[ℝ] (Fin 3 → A) →L[ℝ] A :=
  ∑ j : Fin 3, (ContinuousLinearMap.mul ℝ A).bilinearComp (ContinuousLinearMap.proj j)
    (ContinuousLinearMap.proj j)

theorem dot_apply (f g : Fin 3 → A) : dot A f g = ∑ j, f j * g j := by
  simp only [dot,sum_apply]
  rfl

def product : TraceProduct (Fin 3 → A) A where
  field := a.field
  row := a.eval
  faithful := a.faithful
  dot := dot A
  dot_eval := by
    intro q f g
    rw [dot_apply,map_sum,PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro j _
    change a.eval q (f j * g j) = ⟪a.eval q (f j),a.eval q (g j)⟫
    rw [a.mul,Real.inner_apply,mul_comm]
  one := 1
  one_eval := a.one

theorem field_apply (q : AnglePoint) (f : Fin 3 → A) (j : Fin 3) :
    (a.product.field q f) j = a.eval q (f j) := rfl

/-- The sup-norm algebra of all continuous scalar traces. -/
abbrev Circle := AddCircle (2*π)
abbrev Torus := Circle × Circle
abbrev Scalars := C(Torus,ℝ)

def wrap : AnglePoint → Torus := Prod.map (fun x : ℝ => (x : Circle)) (fun y : ℝ => (y : Circle))

theorem wrap_quotient : Topology.IsQuotientMap wrap := by
  have op : IsOpenMap (fun x : ℝ => (x : Circle)) := QuotientAddGroup.isOpenMap_coe
  have c : Continuous (fun x : ℝ => (x : Circle)) := QuotientAddGroup.continuous_mk
  have s : Function.Surjective (fun x : ℝ => (x : Circle)) := QuotientAddGroup.mk_surjective
  exact (op.prodMap op).isQuotientMap (c.prodMap c) (s.prodMap s)

instance circle_compact : CompactSpace Circle := by
  let : Fact (0 < 2*π) := ⟨two_pi_pos⟩
  infer_instance

def continuousTrace : ScalarTrace Scalars where
  eval q := ContinuousMap.evalCLM ℝ (wrap q)
  mul _ _ _ := rfl
  one _ := rfl
  faithful := by
    intro f h
    ext p
    obtain ⟨q,rfl⟩ := wrap_quotient.surjective p
    exact h q
  continuous f := f.continuous.comp wrap_quotient.continuous
  periodic f := by
    constructor
    · intro x y
      change f (wrap (x+2*π,y)) = f (wrap (x,y))
      simp [wrap]
    · intro x y
      change f (wrap (x,y+2*π)) = f (wrap (x,y))
      simp [wrap]

theorem represent {h : AnglePoint → ℝ} (ch : Continuous h) (ph : SmoothBoundary.Periodic h) :
    ∃ f : Scalars, ∀ q, continuousTrace.eval q f = h q := by
  have px (y : ℝ) : Function.Periodic (fun x => h (x,y)) (2*π) := fun x => ph.first x y
  let u := fun x : Circle => fun y : ℝ => (px y).lift x
  have py (x : Circle) : Function.Periodic (u x) (2*π) := by
    obtain ⟨t,rfl⟩ := (show Function.Surjective (fun r : ℝ => (r : Circle)) from
      QuotientAddGroup.mk_surjective) x
    intro y
    simpa only [u,Function.Periodic.lift_coe] using ph.second t y
  let v := fun p : Torus => (py p.1).lift p.2
  have e : v ∘ wrap = h := by
    funext ⟨x,y⟩
    simp only [Function.comp_apply,v,wrap,Prod.map,u,Function.Periodic.lift_coe]
  have cv : Continuous v := wrap_quotient.continuous_iff.mpr (by rw [e]; exact ch)
  exact ⟨⟨v,cv⟩,fun q => congrFun e q⟩

theorem coversTests : CoversTests (fun f q => continuousTrace.product.row q f) := by
  intro h ch ph
  obtain ⟨f,hf⟩ := represent ch.continuous ph
  exact ⟨f,funext hf⟩

open scoped ContDiff

theorem represent_field (cover : CoversTests (fun f q => a.product.row q f))
    {G : AnglePoint → Space} (cg : ContDiff ℝ ∞ G)
    (pg : ∀ j : Fin 3, SmoothBoundary.Periodic (fun q => G q j)) :
    ∃ f : Fin 3 → A, ∀ q, a.product.field q f = G q := by
  have coord (j : Fin 3) : ContDiff ℝ ∞ (fun q => G q j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp cg
  choose f hf using fun j => cover _ (coord j) (pg j)
  refine ⟨f,fun q => ?_⟩
  ext j
  exact congrFun (hf j) q

/-- The same test coverage used for separation of the area pairing already
suffices to realize the two analytic reference traces at each curved face. -/
theorem reference (cover : CoversTests (fun f q => a.product.row q f)) (i : CurvedFace) :
    ∃ f g : Fin 3 → A, ∀ q,
      a.product.field q f = i.X (i.toTestFace.map q) ∧
      a.product.field q g = i.Y (i.toTestFace.map q) := by
  have per (B : Space → Space) (j : Fin 3) :
      SmoothBoundary.Periodic (fun q => B (i.toTestFace.map q) j) := by
    constructor
    · intro x y
      exact congrArg (fun p => B p j) (by
        simpa [TestFace.map] using i.emb.periodicTorus.torusMap_add_θ (x,y))
    · intro x y
      exact congrArg (fun p => B p j) (by
        simpa [TestFace.map] using i.emb.periodicTorus.torusMap_add_φ (x,y))
  obtain ⟨f,hf⟩ := a.represent_field cover i.ax.contDiff (per i.X)
  obtain ⟨g,hg⟩ := a.represent_field cover i.ay.contDiff (per i.Y)
  exact ⟨f,g,fun q => ⟨hf q,hg q⟩⟩

end ScalarTrace

end PlasmaLean.Circular.Construction.Flow.Persist
