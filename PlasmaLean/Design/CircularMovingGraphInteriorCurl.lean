/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphStackRecovery
public import PlasmaLean.Design.CircularMovingGraphRecoveredVacuum

/-! # Interior curl tests on the three physical regions -/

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

variable {Ψ : Space ≃ₜ Space} {K : Set Space}
variable {S Ω : Set Space} {Y : Space → Space}

variable {i o : CurvedFace} {a b : Space → ℝ} {load : (Space → ℝ) → ℝ}

private theorem fullPair_off (J : BoundaryCurrent 9 i) {A : Space → Space}
    (off : ∀ q, movedPoint Ψ i q ∉ tsupport A) :
    fullPair J B (covector Ψ A) = 0 := by
  have zero (q) : covector Ψ A (i.toTestFace.map q) = 0 := by
    unfold covector
    rw [show A (Ψ (i.toTestFace.map q)) = 0 from image_eq_zero_of_notMem_tsupport (off q),map_zero]
  have z (q) : cross (covector Ψ A (i.toTestFace.map q)) (B (i.toTestFace.map q)) = 0 := by
    change crossBilinear _ _ = 0
    rw [zero,map_zero]
    rfl
  simp only [fullPair,faceCurl,BoundaryCurrent.pair,SmoothBoundary.flux]
  simp_rw [z,zero]
  simp

def InteriorCurl (U K : Set Space) (Y : Space → Space) :=
  ∀ A : Space → Space, ContDiff ℝ 2 A → HasCompactSupport A →
    tsupport A ⊆ interior U ∩ K → (∫ x in U, ⟪fieldCurl A x,Y x⟫) = 0

private theorem point_off (q : Plane) (e : i.toTestFace.map q ∉ interior U) :
    movedPoint Ψ i q ∉ interior (Ψ '' U) := by
  rw [← Ψ.image_interior]
  rintro ⟨z,hz,eq⟩
  exact e ((Ψ.injective eq : z = i.toTestFace.map q) ▸ hz)

theorem WeakStack.interior_curl
    {F G H : Space → Space}
    {u : gradientSpace (core i.R i.z)} {v : gradientSpace (core o.R o.z \ core i.R i.z)}
    {w : gradientSpace (core o.R o.z)ᶜ} (stack : WeakStack Ψ i o K F G H u v w)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z)) :
    InteriorCurl (Ψ '' core i.R i.z) (interior K) (transported Ψ (F + u.val)) ∧
    InteriorCurl (Ψ '' (core o.R o.z \ core i.R i.z)) (interior K) (transported Ψ (G + v.val)) ∧
    InteriorCurl (Ψ '' (core o.R o.z)ᶜ) (interior K) (transported Ψ (H + w.val)) := by
  obtain ⟨_,_,_,I,J,M,N,r⟩ := stack
  have inside (j : CurvedFace) (q : Plane) : j.toTestFace.map q ∉ core j.R j.z :=
    fun m => pathComponentIn_subset m (mem_range_self _)
  have outside (j : CurvedFace) (out : j.Outward (core j.R j.z)) (q : Plane) :
      j.toTestFace.map q ∉ interior (core j.R j.z)ᶜ := by
    rw [interior_compl,j.closure_core_eq out]
    exact fun m => m (Or.inr (mem_range_self _))
  refine ⟨?_,?_,?_⟩
  · intro A c k s
    rw [(r A c k (s.trans inter_subset_right)).1,
      fullPair_off I (fun q h => point_off q
        (fun m => inside i q (interior_subset m)) (s h).1),neg_zero]
  · intro A c k s
    rw [(r A c k (s.trans inter_subset_right)).2.1,
      fullPair_off J (fun q h => point_off q
        (fun m => outside i oi q (interior_mono (sdiff_subset_compl _ _) m)) (s h).1),
      fullPair_off M (fun q h => point_off (U := core o.R o.z \ core i.R i.z) q (fun m => inside o q (interior_subset m).1) (s h).1),
      sub_zero]
  · intro A c k s
    rw [(r A c k (s.trans inter_subset_right)).2.2,
      fullPair_off N (fun q h => point_off q (outside o oo q) (s h).1)]

structure PhysicalRegion (U S : Set Space) (Y W : Space → Space) : Prop where
  regular : ContDiff ℝ 2 W
  agrees : ∀ᵐ x ∂volume.restrict U, x ∈ S → W x = Y x
  vacuum : VacuumField (interior U ∩ interior S) W
  flux : NoFlux U (interior S) W

theorem physical_region (r : Recovered U S Y) (s : S ⊆ interior K)
    (nf : NoFlux U (interior K) Y) (c : InteriorCurl U (interior K) Y) :
    ∃ W : Space → Space, PhysicalRegion U S Y W := by
  obtain ⟨W,d,a,v,f⟩ := r.vacuum nf (fun A ca ka sub =>
    c A ca ka (fun _ m => ⟨(sub m).1.1,(sub m).2⟩))
  have p : interior S ⊆ interior K := interior_subset.trans s
  rw [interior_interior,inter_eq_self_of_subset_left p] at f
  rw [interior_interior,inter_eq_self_of_subset_left (inter_subset_right.trans p)] at v
  exact ⟨W,d,a,v,f⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
