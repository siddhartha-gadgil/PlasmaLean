/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionTraceRate

/-! # Local recovery of the exact interface labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Faces

variable {i : CurvedFace} {Ψ : Space ≃ₜ Space}

/-- A point of the interface in a narrow enough tube has zero signed depth. -/
theorem zero_depth (a : i.Outward (core i.R i.z)) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : BoxPoint, |z.1| < d → i.tube z ∈ range i.toTestFace.map →
      z.1 = 0 := by
  obtain ⟨d,p,s⟩ := a
  refine ⟨d,p,?_⟩
  rintro ⟨r,q⟩ h m
  have e : i.tube (r,q) ∈ frontier (core i.R i.z) := by
    rw [← face ⟨d,p,s⟩]
    exact m
  rcases lt_trichotomy r 0 with n | n | n
  · have f := (s (-r) ⟨neg_pos.mpr n,(neg_le_abs _).trans_lt h⟩ q).1
    rw [neg_neg] at f
    exact (pathComponentIn_subset f m).elim
  · exact n
  · exact ((s r ⟨n,(le_abs_self _).trans_lt h⟩ q).2 e.1).elim

theorem projection (a : i.Outward (core i.R i.z)) (q : Plane) :
    ∃ L : Space → Plane, DifferentiableAt ℝ L (i.toTestFace.map q) ∧
      L (i.toTestFace.map q) = q ∧ ∀ᶠ y in 𝓝 (i.toTestFace.map q),
        y ∈ range i.toTestFace.map → i.toTestFace.map (L y) = y := by
  obtain ⟨T,an,left,right,_⟩ := i.tube_inverse q
  have base : T (i.toTestFace.map q) = (0,q) := by
    simpa [CurvedFace.tube,CurvedFace.ray] using left.self_of_nhds
  refine ⟨fun y => (T y).2,an.differentiableAt.snd,congrArg Prod.snd base,?_⟩
  obtain ⟨d,p,h⟩ := zero_depth a
  have near : ∀ᶠ y in 𝓝 (i.toTestFace.map q), |(T y).1| < d :=
    an.continuousAt.fst.abs.eventually (gt_mem_nhds (by simpa [base] using p))
  filter_upwards [near,right] with y n e m
  have k : (T y).1 = 0 := h _ n (by rwa [e])
  exact (show i.toTestFace.map (T y).2 = i.tube (T y) by
    simp [CurvedFace.tube,CurvedFace.ray,k]).trans e

/-- A differentiable inverse to the interface parametrization, on the
interface near any chosen representative of the angles. -/
theorem moved_projection (r : RegularMove Ψ) (a : i.Outward (core i.R i.z))
    (q : Plane) :
    ∃ L : Space → Plane, DifferentiableAt ℝ L (movedPoint Ψ i q) ∧
      L (movedPoint Ψ i q) = q ∧ ∀ᶠ y in 𝓝 (movedPoint Ψ i q),
        y ∈ range (movedPoint Ψ i) → movedPoint Ψ i (L y) = y := by
  obtain ⟨L,h,b,e⟩ := projection a q
  have eq : Ψ.symm (movedPoint Ψ i q) = i.toTestFace.map q := Ψ.symm_apply_apply _
  have d : DifferentiableAt ℝ L (Ψ.symm (movedPoint Ψ i q)) := eq.symm ▸ h
  have t : Tendsto Ψ.symm (𝓝 (movedPoint Ψ i q)) (𝓝 (i.toTestFace.map q)) := by
    simpa only [eq] using Ψ.symm.continuous.tendsto (movedPoint Ψ i q)
  refine ⟨L ∘ Ψ.symm,d.comp _ (r.backward.differentiable (by norm_num) _),?_,?_⟩
  · rw [Function.comp_apply,eq,b]
  filter_upwards [t.eventually e] with y k m
  have n : Ψ.symm y ∈ range i.toTestFace.map := by
    obtain ⟨x,rfl⟩ := m
    exact ⟨x,(Ψ.symm_apply_apply _).symm⟩
  exact (congrArg Ψ (k n)).trans (Ψ.apply_symm_apply _)

end Faces

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
