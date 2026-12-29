/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Topology.Separation.Connected
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFinite

/-! # Independent tests at arbitrarily many points of the outer sheet -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {E : Submodule ℝ (Plane → ℝ)} {f₀ g₀ w : Plane → ℝ}
variable {d : ℝ × Space}


include u

/-- No finite-dimensional subspace contains all smooth normal speeds.
An ambient bump isolates any one of finitely many points, including
points whose angular coordinate lies on a seam. -/
theorem missing_speed (E : Submodule ℝ (Plane → ℝ)) [FiniteDimensional ℝ E] :
    ∃ g ∈ speeds Ψ o, g ∉ E := by
  classical
  by_contra! b
  let S := range (movedPoint Ψ o)
  have n : S.Nontrivial := by
    dsimp only [S]
    rw [u.last]
    exact torus_nontrivial v.dom.outer
  have p : S.Infinite :=
    (isPreconnected_range (u.reg.point_smooth o).continuous).infinite_of_nontrivial n
  choose y h using (fun x : S => show ∃ z, movedPoint Ψ o z = x.val from x.property)
  let L : S → Module.Dual ℝ E := fun x => (LinearMap.proj (y x)).comp E.subtype
  have d : LinearIndependent ℝ L := by
    rw [linearIndependent_iff']
    intro s g a x hx
    let K : Set Space := Subtype.val '' (↑(s.erase x) : Set S)
    have f : IsClosed K := ((s.erase x).finite_toSet.image Subtype.val).isClosed
    have w : {x.val} ⊆ Kᶜ := by
      rintro _ rfl ⟨z,j,e⟩
      exact (Finset.mem_erase.mp j).1 (Subtype.ext e)
    obtain ⟨φ,c,_,t,r⟩ := Drift.cutoff_exists isCompact_singleton f.isOpen_compl w
    let V := fun z => φ z • movedNormal Ψ o (y x)
    have v : ContDiff ℝ 2 V := (c.of_le (by norm_num)).smul contDiff_const
    let Z : E := ⟨trace Ψ o V,b _ ⟨V,v,rfl⟩⟩
    have j := LinearMap.congr_fun a Z
    rw [LinearMap.sum_apply,Finset.sum_eq_single_of_mem x hx] at j
    · change g x * ⟪φ (movedPoint Ψ o (y x)) • movedNormal Ψ o (y x),
        movedNormal Ψ o (y x)⟫ = 0 at j
      rwa [h x,(r _ (mem_singleton _)).self_of_nhds,one_smul,real_inner_self_eq_norm_sq,
        u.reg.normal_unit,one_pow,mul_one] at j
    intro z hz ne
    have k : z.val ∈ K := mem_image_of_mem _ (Finset.mem_erase.mpr ⟨ne,hz⟩)
    change g z * ⟪φ (movedPoint Ψ o (y z)) • movedNormal Ψ o (y x),
      movedNormal Ψ o (y z)⟫ = 0
    rw [h z,image_eq_zero_of_notMem_tsupport (fun e => t e k),
      zero_smul,inner_zero_left,mul_zero]
  exact p d.finite

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
