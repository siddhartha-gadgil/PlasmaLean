/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchTripleData

/-! # Rigid transformations preserve the average probe -/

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

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

namespace Triple

open Envelope

variable {D : Set Space} {P : Space ≃ₜ Space} {Q : ℝ → Space ≃ₜ Space}
    {x y : Space} {v : Labels} {z : Probe} {t : ℝ}



theorem orthogonal (b : Isometry P) :
    ∃ L : Space ≃ₗᵢ[ℝ] Space, ∀ x y, L (x-y) = P x - P y := by
  let O := fun x => P x - P 0
  have l (n) : ∃ m : Space, ∀ x, ⟪n,O x⟫ = ⟪m,x⟫ := by
    obtain ⟨m,h⟩ := rigid_projection b n
    exact ⟨m,fun x => by rw [show O x = P x - P 0 from rfl,inner_sub_right,h,add_sub_cancel_right]⟩
  have j (x y : Space) : O (x+y) = O x + O y := by
    apply ext_inner_left ℝ
    intro n
    obtain ⟨m,h⟩ := l n
    rw [h,inner_add_right,inner_add_right,h,h]
  have k (r : ℝ) (x : Space) : O (r • x) = r • O x := by
    apply ext_inner_left ℝ
    intro n
    obtain ⟨m,h⟩ := l n
    rw [h,real_inner_smul_right,real_inner_smul_right,h]
  let A : Space →ₗ[ℝ] Space := ⟨⟨O,j⟩,k⟩
  have e : Function.Bijective A := by
    change Function.Bijective O
    refine ⟨fun x y h => P.injective (sub_left_inj.mp h),
      fun y => ⟨P.symm (y + P 0),?_⟩⟩
    simp [O]
  have i (x : Space) : ‖O x‖ = ‖x‖ := by
    rw [show O x = P x - P 0 from rfl,← dist_eq_norm,b.dist_eq,dist_zero_right]
  let L : Space ≃ₗᵢ[ℝ] Space := ⟨LinearEquiv.ofBijective A e,i⟩
  refine ⟨L,fun x y => ?_⟩
  rw [map_sub]
  exact sub_sub_sub_cancel_right _ _ _

theorem rotate_integral (L : Space ≃ₗᵢ[ℝ] Space) (f : Probe → ℝ) (r : ℝ) :
    (∫ z in closedBall (0:Probe) r, f (Prod.map L L z)) =
      ∫ z in closedBall (0:Probe) r, f z := by
  have m : MeasurePreserving (Prod.map L L) volume volume :=
    L.measurePreserving.prod L.measurePreserving
  have e : MeasurableEmbedding (Prod.map L L) :=
    (L.toHomeomorph.prodCongr L.toHomeomorph).measurableEmbedding
  have b : Prod.map L L ⁻¹' (closedBall (0:Probe) r) = closedBall (0:Probe) r := by
    ext ⟨x,y⟩
    simp [mem_closedBall,Prod.norm_def]
  have h := m.restrict_preimage (measurableSet_closedBall (x:=(0:Probe)) (ε:=r))
  rw [b] at h
  exact h.integral_comp e f

theorem cost_map {x' y' : Space} (j : Q 0 = Homeomorph.refl _) {L : Space ≃ₗᵢ[ℝ] Space}
    (h : ∀ x y, L (x-y) = P x - P y)
    (a : Q t x = P x') (b : Q t y = P y') (z : Space) :
    cost Q t (L z) x y = cost Q 0 z x' y' := by
  rw [cost,a,b,← h,← map_sub,L.norm_map,cost,j]
  rfl

theorem rotate_value (e : Q 0 = Homeomorph.refl _) {L : Space ≃ₗᵢ[ℝ] Space}
    (h : ∀ x y, L (x-y) = P x - P y)
    (i : Q t '' D = P '' D) (z : Probe) :
    topValue (domain D) (sum (cost Q)) t (Prod.map L L z) =
      topValue (domain D) (sum (cost Q)) 0 z := by
  apply congrArg sSup
  ext y
  constructor
  · rintro ⟨⟨x,w,u⟩,⟨hx,hw,hu⟩,rfl⟩
    obtain ⟨x',a,ax⟩ := i.subset (mem_image_of_mem (Q t) hx)
    obtain ⟨w',b,bw⟩ := i.subset (mem_image_of_mem (Q t) hw)
    obtain ⟨u',c,cu⟩ := i.subset (mem_image_of_mem (Q t) hu)
    refine ⟨(x',w',u'),⟨a,b,c⟩,?_⟩
    exact (congrArg₂ (·+·) (cost_map e h ax.symm cu.symm z.1)
      (cost_map e h bw.symm cu.symm z.2)).symm
  rintro ⟨⟨x,w,u⟩,⟨hx,hw,hu⟩,rfl⟩
  obtain ⟨x',a,ax⟩ := i.symm.subset (mem_image_of_mem P hx)
  obtain ⟨w',b,bw⟩ := i.symm.subset (mem_image_of_mem P hw)
  obtain ⟨u',c,cu⟩ := i.symm.subset (mem_image_of_mem P hu)
  refine ⟨(x',w',u'),⟨a,b,c⟩,?_⟩
  exact congrArg₂ (·+·) (cost_map e h ax cu z.1) (cost_map e h bw cu z.2)

end Triple

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
