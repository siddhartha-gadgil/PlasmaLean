/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchGalerkinBalance

/-! # Moments of smooth interior displacements separate compact C¹ tests -/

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

namespace Galerkin

open Quadratic

variable {ι : Type} [Fintype ι] {D : Set Space}
    {Y W : ι → Space → Space} {F : Space → Space} {x : Space} {t : ℝ}
variable {B X : Space → Space} {S : ℝ → Space ≃ₜ Space}
    {μ σ q γ : ℝ} {K Ω : Set Space}


def SmoothTest (D : Set Space) (X : Space → Space) :=
  ContDiff ℝ 3 X ∧ HasCompactSupport X ∧ tsupport X ⊆ D

variable (b : Side D B) (h : ∀ i, Test D (W i))

/-- The range of the finite observation map on compact interior
displacements. -/
def moments (b : Side D B) (h : ∀ i, Test D (W i)) : Submodule ℝ (ι → ℝ) where
  carrier := {r | ∃ X, SmoothTest D X ∧ ∀ i, pairing D (W i) X = r i}
  zero_mem' := ⟨0,⟨contDiff_const,by simp [HasCompactSupport],by simp⟩,by simp [pairing]⟩
  add_mem' := by
    rintro r s ⟨X,⟨c,k,l⟩,p⟩ ⟨V,⟨d,m,n⟩,q⟩
    refine ⟨X+V,⟨c.add d,k.add m,(tsupport_add _ _).trans (union_subset l n)⟩,?_⟩
    intro i
    rw [Pi.add_apply,← p,← q]
    simp only [pairing,Pi.add_apply,inner_add_right]
    exact integral_add (int_pair b (h i).1.continuous c.continuous)
      (int_pair b (h i).1.continuous d.continuous)
  smul_mem' := by
    rintro a r ⟨X,⟨c,k,l⟩,p⟩
    refine ⟨a • X,⟨c.const_smul a,k.smul_left,(tsupport_smul_subset_right (fun _ => a) X).trans l⟩,?_⟩
    intro i
    rw [Pi.smul_apply,← p]
    simp only [pairing,Pi.smul_apply,real_inner_smul_right,smul_eq_mul,integral_const_mul]

include b h

theorem null_pairing {c : ι → ℝ}
    (g : ∀ r ∈ moments b h, ∑ i, c i * r i = 0)
    (e : SmoothTest D X) :
    pairing D (shift W c) X = 0 := by
  have p : (fun i => pairing D (W i) X) ∈ moments b h := ⟨X,e,fun _ => rfl⟩
  have j (i) := int_pair b (h i).1.continuous e.1.continuous
  unfold pairing shift
  simp_rw [sum_inner,real_inner_smul_left]
  rw [integral_finsetSum _ (fun i _ => (j i).const_mul (c i))]
  simp_rw [integral_const_mul]
  exact g _ p

theorem separates (o : IsOpen D) {c : ι → ℝ}
    (g : ∀ r ∈ moments b h, ∑ i, c i * r i = 0) :
    shift W c = 0 := by
  have l : Continuous (shift W c) :=
    continuous_finsetSum _ (fun i _ => (continuous_const (y:=c i)).smul (h i).1.continuous)
  have a (p : Space) : (fun x => ⟪shift W c x,p⟫) = 0 := by
    have m := int_pair b l (continuous_const (y:=p))
    have k : ∀ᵐ x ∂volume, x ∈ D → ⟪shift W c x,p⟫ = 0 := by
      apply o.ae_eq_zero_of_integral_contDiff_smul_eq_zero m.locallyIntegrableOn
      intro φ d e t
      let X := φ • fun _ : Space => p
      have v : SmoothTest D X := ⟨(d.of_le (by norm_num)).smul contDiff_const,
        e.smul_right,(tsupport_smul_subset_left φ _).trans t⟩
      have n := null_pairing b h g v
      simp only [pairing,X,Pi.smul_apply',real_inner_smul_right] at n
      simp only [smul_eq_mul]
      rw [← n]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport φ from
            fun j => hx (t j)),zero_mul])).symm
    apply Measure.eq_of_ae_eq (μ:=volume) _ (l.inner continuous_const) continuous_const
    filter_upwards [k] with x hx
    by_cases i : x ∈ D
    · exact hx i
    have j (r) : W r x = 0 := image_eq_zero_of_notMem_tsupport
      (show x ∉ tsupport (W r) from fun f => i ((h r).2.2 f))
    simp [shift,j]
    rfl
  ext1 x
  have j : ⟪shift W c x,shift W c x⟫ = 0 := congrFun (a (shift W c x)) x
  exact inner_self_eq_zero.mp j

theorem moments_top (o : IsOpen D) (d : LinearIndependent ℝ W) :
    moments b h = ⊤ := by
  by_contra n
  obtain ⟨L,w,m⟩ := (moments b h).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr n)
  let c := fun i => L (Pi.basisFun ℝ ι i)
  have v (r : ι → ℝ) : L r = ∑ i, c i * r i := by
    have j := congrArg L ((Pi.basisFun ℝ ι).sum_repr r)
    rw [map_sum] at j
    rw [← j]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [map_smul,Pi.basisFun_repr,smul_eq_mul,mul_comm])
  have g (r) (x : r ∈ moments b h) : ∑ i, c i * r i = 0 := by
    rw [← v]
    exact m x
  have s : ∑ i, c i • W i = 0 := by
    ext1 x
    rw [Finset.sum_apply]
    exact congrFun (separates b h o g) x
  have q := Fintype.linearIndependent_iff.mp d c s
  apply w
  ext1 r
  simp [v,q]

theorem dual (o : IsOpen D) (d : LinearIndependent ℝ W) : ∃ Y, Dual D W Y := by
  classical
  let e := fun j : ι => fun i => if i = j then (1:ℝ) else 0
  have t (j) : e j ∈ moments b h := by rw [moments_top b h o d]; exact Submodule.mem_top
  choose Y f k using t
  exact ⟨Y,⟨fun j => (f j).1,fun j => (f j).2.1,fun j => (f j).2.2⟩,h,fun i j => k j i⟩

end Galerkin

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
