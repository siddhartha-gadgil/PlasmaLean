/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphExteriorObservation
public import PlasmaLean.Design.CircularMovingGraphExteriorSum
public import PlasmaLean.Design.CircularMovingGraphSegmentCorrection

/-! # Physical realization of the incident operator on the moved exterior -/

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
open scoped ShapeCoefficient ContDiff

variable {D : SurfacePair →ₗ[ℝ] (Space → Space)} {i o : CurvedFace}
    {L : Set Space}


variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
theorem exterior_increment {K S : Set Space} {n : ℕ} {l : ℝ}
    {j : Jet K n} {I B P : Space → Space}
    (oo : o.Outward (core o.R o.z)) (co : IsCompact (closure (core o.R o.z)))
    (op : IsOpen (core o.R o.z)) (cp : IsCompact L) (fix : ∀ t x, x ∉ L → D t x = 0)
    {x : SurfacePair} {Ψ : Space ≃ₜ Space} (mov : ∀ y, Ψ y = y + D x y)
    (h : RegularMove Ψ) (win : L ⊆ interior S)
    (inc : closure (Ψ '' core o.R o.z) ⊆ interior S) (sub : S ⊆ interior K)
    (img : Ψ '' core o.R o.z = pathComponentIn (range (movedPoint Ψ o))ᶜ (circle 0))
    (a : HarmonicSide (core o.R o.z)ᶜ)
    (ma : MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ))
    (base : EqOn B (I + a.Y) (core o.R o.z)ᶜ)
    (agree : ∀ y : K, jetValue j y = l • I y)
    (ci : ContDiffOn ℝ 2 I (interior K)) (div : ∀ y ∈ interior K, fieldDiv I y = 0)
    {u : gradientSpace (core o.R o.z)ᶜ} (sol : WeakCorrection D (core o.R o.z)ᶜ B x u)
    (r : PhysicalRegion (Ψ '' (core o.R o.z)ᶜ) S (transported Ψ (B + u.val)) P)
    (tan : ∀ q, ⟪P (movedPoint Ψ o q),movedNormal Ψ o q⟫ = 0)
    {ζ : Space → ℝ} (c : ContDiff ℝ 2 ζ) (k : HasCompactSupport ζ)
    (d : ∀ y ∈ Ψ '' (core o.R o.z)ᶜ,
      HasFDerivAt ζ (innerSL ℝ (transported Ψ I y - I y)) y) :
    ExteriorTrace l j (movedPoint Ψ o) (P ∘ movedPoint Ψ o) := by
  have sk : interior S ⊆ interior K := interior_subset.trans sub
  have result := relative_realization D o oo co op h cp fix mov sol win inc a ma base r
    ((ci.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).mono sk)
    (fun y m => div y (sk m.2)) c k d
  rw [image_compl_eq Ψ.bijective,img] at result
  obtain ⟨g,m,e⟩ := result
  refine ⟨scale_harmonic g l,m.const_smul l,?_,?_⟩
  · intro q p
    have mem : movedPoint Ψ o q ∈ interior S := by
      apply inc
      rw [← Ψ.image_closure,o.closure_core_eq oo]
      exact mem_image_of_mem Ψ (.inr (mem_range_self q))
    rw [agree]
    change l • I (movedPoint Ψ o q) + l • g.Y (movedPoint Ψ o q) = _
    rw [← smul_add,e _ mem]
    rfl
  · intro q
    obtain ⟨y,hy⟩ := h.tangent_vector o q (tan q)
    exact ⟨l • y,by rw [map_smul,hy]; rfl⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
