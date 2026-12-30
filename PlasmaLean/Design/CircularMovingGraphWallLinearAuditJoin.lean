/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditInterior

/-! # Joining independent interior tests and recognizing their mass -/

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

include u in
theorem interior_motion {I J : Space → Space} (ci : ContDiff ℝ 1 I)
    (cj : ContDiff ℝ 1 J) (si : tsupport I ⊆ interior (Core v))
    (sj : tsupport J ⊆ interior (Middle v)) :
    WallMotion i o Ψ W 0 0 I J 0 := by
  have core {a : CurvedFace} {P : Set Space} (e : Ψ '' core a.R a.z = P) (z : Plane) :
      movedPoint Ψ a z ∉ P := by
    rw [← e]
    rintro ⟨y,h,eq⟩
    exact disjoint_left.mp a.core_off.symm (mem_range_self z)
      ((show y = a.toTestFace.map z from Ψ.injective eq) ▸ h)
  refine ⟨ci,cj,contDiff_const,by simp,?_,?_,?_,by simp⟩
  · intro z
    have m : movedPoint Ψ i z ∉ tsupport I := fun h => core u.inner z (interior_subset (si h))
    simp [image_eq_zero_of_notMem_tsupport m]
  · intro z
    have m : movedPoint Ψ i z ∉ tsupport J := by
      intro h
      have a := sj h
      rw [Middle,Set.sdiff_eq,interior_inter,interior_compl] at a
      apply a.2
      rw [← u.inner,← Ψ.image_closure,i.closure_core_eq u.ref.oi]
      exact mem_image_of_mem _ (Or.inr (mem_range_self z))
    simp [image_eq_zero_of_notMem_tsupport m]
  intro z
  have m : movedPoint Ψ o z ∉ tsupport J := fun h => core u.outer z (interior_subset (sj h)).1
  simp [image_eq_zero_of_notMem_tsupport m]

theorem mass_ext (hr : 0 < ρ) (hs : 0 < σ) {x y : Dilation.KineticSpace v}
    (a : coreField v ρ x = coreField v ρ y)
    (b : shellField v σ x = shellField v σ y) : x = y := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change (√ρ)⁻¹ • x.ofLp.1 = (√ρ)⁻¹ • y.ofLp.1 at a
    simpa only [smul_inv_smul₀ (Real.sqrt_pos.mpr hr).ne'] using
      congrArg (fun z : ShellL2 (Core v) => √ρ • z) a
  change (√σ)⁻¹ • x.ofLp.2 = (√σ)⁻¹ • y.ofLp.2 at b
  simpa only [smul_inv_smul₀ (Real.sqrt_pos.mpr hs).ne'] using
    congrArg (fun z : ShellL2 (Middle v) => √σ • z) b

theorem interior_cost (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ) (M N : ℝ) :
    ∃ L : ℝ, ∀ (a : Motion i o Ψ), WallMotion i o Ψ W (first a) (last a) (X a) (Y a) 0 →
      Load.energy (Core v) (X a) ≤ M → Load.energy (Core v) (frozen (X a) v.F) ≤ M →
      (∫ x in Core v, fieldDiv (X a) x ^ 2) ≤ M →
      Load.energy (Middle v) (Y a) ≤ N → Load.energy (Middle v) (frozen (Y a) v.G) ≤ N →
      (∫ x in Middle v, fieldDiv (Y a) x ^ 2) ≤ N → ‖s.i a‖ ≤ L := by
  obtain ⟨A,pA,h⟩ := graph_upper u s pm hr hs
  refine ⟨√(A*(M+N)+(γ*p*M+γ*q*N)+(ρ*M+σ*N)),?_⟩
  intro a d m n t l r y
  have z : Load.energy (Exterior v W) (frozen 0 (H+v.correction.Y)) = 0 := by
    have e : frozen 0 (H+v.correction.Y) = 0 := by
      have w : (fun y => cross ((0 : Space → Space) y) ((H+v.correction.Y) y)) =
          (fun _ => (0:Space)) := by ext y i; simp [cross]
      rw [frozen,w]
      ext y i
      fin_cases i <;> simp [fieldCurl,curlOp]
    simp [Load.energy,e]
  apply Real.le_sqrt_of_sq_le
  apply (h a d).trans
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ pA)
    (add_le_add (mul_le_mul_of_nonneg_left t (mul_pos pg pp).le)
      (mul_le_mul_of_nonneg_left y (mul_pos pg pq).le)))
    (add_le_add (mul_le_mul_of_nonneg_left m hr.le) (mul_le_mul_of_nonneg_left l hs.le))
  unfold wallMagnetic
  erw [z,add_zero]
  exact add_le_add n r

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
