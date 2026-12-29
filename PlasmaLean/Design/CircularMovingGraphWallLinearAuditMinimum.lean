/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditSurjective

/-! # A canonical linear lifting minimizing the shifted energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

theorem minimum_section {E R : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup R] [NormedSpace ℝ R] (T : E →L[ℝ] R) :
    ∃ L : T.toLinearMap.range →ₗ[ℝ] E,
      (∀ y, T (L y) = y.val) ∧
      ∀ y x, T x = y.val → ‖x‖^2 = ‖L y‖^2 + ‖x-L y‖^2 := by
  let K := T.toLinearMap.ker
  have : CompleteSpace K := T.isClosed_ker.completeSpace_coe
  obtain ⟨A,h⟩ := T.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict T.toLinearMap)
  let L := A - K.starProjection.toLinearMap.comp A
  have r (y) : T (L y) = y.val := by
    have e : T (A y) = y.val := congrArg Subtype.val (LinearMap.congr_fun h y)
    change T (A y - K.starProjection (A y)) = _
    rw [map_sub,e,show T (K.starProjection (A y)) = 0 from K.starProjection_apply_mem _,sub_zero]
  refine ⟨L,r,?_⟩
  intro y x e
  have p : x-L y ∈ K := by
    change T (x-L y) = 0
    rw [map_sub,e,r,sub_self]
  have t : L y ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal (A y)
  have a := (Submodule.mem_orthogonal K (L y)).mp t _ p
  have b := norm_add_sq_real (x-L y) (L y)
  rw [sub_add_cancel,a,mul_zero,add_zero,add_comm] at b
  exact b

variable (k : Labels u s)

def joint := k.f.prod k.g

/-- The range of joint is the full pair of half-order spaces. In their
Fourier norm the linear extension has a uniform bound. -/
theorem minimum_lift (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ) :
    ∃ (L : (joint u s k).toLinearMap.range →ₗ[ℝ] s.V) (M : ℝ), 0 ≤ M ∧
      ∀ z, joint u s k (L z) = z.val ∧
        ‖L z‖^2 ≤ M*(i.loadHalf z.val.1 + o.loadHalf z.val.2) ∧
        ∀ x, joint u s k x = z.val → ‖x‖^2 = ‖L z‖^2 + ‖x-L z‖^2 := by
  obtain ⟨r⟩ := normal_exists u s pm pg
  obtain ⟨M,p,b⟩ := right_inverse_bound u s k pm pp pq pg hr hs
  obtain ⟨L,a,e⟩ := minimum_section (joint u s k)
  refine ⟨L,M,p,?_⟩
  intro z
  refine ⟨a z,?_,e z⟩
  have d : z.val ∈ range (fun x => (k.f x,k.g x)) := z.property
  rw [trace_range u s k r pm pp pq pg hr hs] at d
  obtain ⟨x,f,g,h⟩ := b z.val.1 z.val.2 (half_iff.mpr d.1) (half_iff.mpr d.2)
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans
    ((e z x (Prod.ext f g)).symm.le.trans h)

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
