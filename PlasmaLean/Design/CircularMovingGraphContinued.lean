/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphExteriorRealization
public import PlasmaLean.Design.CircularMovingGraphExteriorHarmonic
public import PlasmaLean.Design.CircularMovingGraphStackClassical

/-! # A reference harmonic correction continued across the outer face -/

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
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

open Metric


variable {Ψ : Space ≃ₜ Space}



theorem move_subset {Ω : Set Space} (op : IsOpen Ω) (inc : U ⊆ Ω)
    (cl : IsClosed U) (cp : IsCompact L) (c : Continuous (fun p : X × Space => D p.1 p.2))
    (fix : ∀ t y, y ∉ L → D t y = 0) :
    ∀ᶠ t in 𝓝 (0 : X), ∀ Ψ : Space ≃ₜ Space, (∀ y, Ψ y = y + D t y) → Ψ '' U ⊆ Ω := by
  have m : ({0} : Set X) ×ˢ (U ∩ L) ⊆ (fun p : X × Space => p.2 + D p.1 p.2) ⁻¹' Ω := by
    rintro ⟨t,x⟩ ⟨rfl : t = 0,hx⟩
    change x + D 0 x ∈ Ω
    simpa using inc hx.1
  obtain ⟨V,T,v,_,m',n,sub⟩ := generalized_tube_lemma isCompact_singleton (cp.inter_left cl)
    (op.preimage (continuous_snd.add c)) m
  filter_upwards [v.mem_nhds (m' (mem_singleton _))] with t ht Ψ mov
  rintro _ ⟨x,hx,rfl⟩
  rw [mov]
  by_cases l : x ∈ L
  · exact sub (show (t,x) ∈ V ×ˢ T from ⟨ht,n ⟨hx,l⟩⟩)
  rw [fix t x l,add_zero]
  exact inc hx

theorem add_reference {Ω : Set Space} (sub : U ⊆ Ω)
    (a : HarmonicSide Ω) (b : HarmonicSide U)
    (ma : MemLp a.Y 2 (volume.restrict Ω)) (mb : MemLp b.Y 2 (volume.restrict U)) :
    ∃ g : HarmonicSide U, MemLp g.Y 2 (volume.restrict U) ∧ g.Y = a.Y + b.Y := by
  refine ⟨⟨a.u + b.u,a.Y + b.Y,a.cu.add b.cu,a.cy.add b.cy,by simpa [Pi.add_def] using a.decay.add b.decay,
    ?_,?_⟩,(ma.mono_measure (Measure.restrict_mono sub le_rfl)).add mb,rfl⟩
  · intro x m v
    rw [fderiv_add (a.cu.differentiable one_ne_zero x) (b.cu.differentiable one_ne_zero x),
      add_apply,a.grad x (sub m),b.grad x m,Pi.add_apply,inner_add_left]
  · intro x m
    rw [fieldDiv,fderiv_add (a.cy.differentiable one_ne_zero x) (b.cy.differentiable one_ne_zero x),
      show ∀ A B : Space →L[ℝ] Space, divOp (A+B) = divOp A + divOp B from
        fun A B => by simp [divOp,Finset.sum_add_distrib],← fieldDiv,← fieldDiv,a.harm x (sub m),b.harm x m,add_zero]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
