/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteRelativePath

/-! # Equality of the enclosed regions for compatible boundary values -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Relative

open WallVacuum

variable {D W O : Set Space} {B V X Y Z L : Space → Space} {Φ χ : Space ≃ₜ Space}
    {U : Space → Space} {E : Plane → Space} {r t : ℝ} {x : Space}

def Small (W : Set Space) (Φ : Space ≃ₜ Space) :=
  ∃ V, Chart W V Φ ∧ ContDiff ℝ 2 V ∧ Size V (1/4) ∧ tsupport V ⊆ W

variable (w : Small W Φ) (z : Small W χ)
include w z

theorem stays (e : EqOn Φ χ O) (hx : x ∉ O) (ht : t ∈ Icc (0:ℝ) 1) :
    JoinedIn Oᶜ x (Φ.symm (blend Φ χ (t,x))) := by
  obtain ⟨V,g,v,a,_⟩ := w
  obtain ⟨X,h,u,b,_⟩ := z
  let f := fun s => Φ.symm (blend Φ χ (s,x))
  have cf : Continuous f :=
    Φ.symm.continuous.comp ((smooth g h).continuous.comp (continuous_id.prodMk continuous_const))
  have p := (convex_Icc (0:ℝ) 1).isPathConnected ⟨t,ht⟩
  have y := ((p.joinedIn 0 (left_mem_Icc.mpr zero_le_one) t ht).map cf.continuousOn)
  have q : f 0 = x := by simp [f]
  rw [q] at y
  apply y.mono
  rintro _ ⟨s,hs,rfl⟩ k
  apply hx
  have d : blend Φ χ (s,f s) = blend Φ χ (s,x) :=
    (fixed (e k) s).trans (Φ.apply_symm_apply _)
  exact (injective g h v a u b hs d) ▸ k

theorem component (e : EqOn Φ χ O) (ht : t ∈ Icc (0:ℝ) 1) :
    Φ.symm (blend Φ χ (t,x)) ∈ pathComponentIn Oᶜ (circle 0) ↔
      x ∈ pathComponentIn Oᶜ (circle 0) := by
  by_cases h : x ∈ O
  · simp only [fixed (e h),Φ.symm_apply_apply]
  have m := stays w z e h ht
  exact ⟨fun r => JoinedIn.trans r m.symm,fun r => JoinedIn.trans r m⟩

variable {R S : ℝ → ℝ → ℝ}

theorem cell (e : EqOn Φ χ (range (torusMap R S))) :
    Φ '' core R S = χ '' core R S := by
  ext y
  obtain ⟨x,rfl⟩ := χ.surjective y
  rw [χ.injective.mem_set_image,Φ.image_eq_preimage_symm,mem_preimage]
  simpa only [finish,core] using component (x:=x) w z e (right_mem_Icc.mpr zero_le_one)

theorem gap (e : EqOn Φ χ (range (torusMap R S))) (hx : x ∈ W \ core R S)
    (ht : t ∈ Icc (0:ℝ) 1) : blend Φ χ (t,x) ∈ Φ '' (W \ core R S) := by
  have no : Φ.symm (blend Φ χ (t,x)) ∉ core R S := mt (component w z e ht).mp hx.2
  obtain ⟨V,g,v,a,_⟩ := w
  obtain ⟨X,h,u,b,_⟩ := z
  rw [gap_image g,Φ.image_eq_preimage_symm]
  refine ⟨?_,no⟩
  by_contra out
  have s : Φ (blend Φ χ (t,x)) = χ (blend Φ χ (t,x)) :=
    (g.fixed out).trans (h.fixed out).symm
  have r : blend Φ χ (t,blend Φ χ (t,x)) = blend Φ χ (t,x) :=
    (fixed s t).trans (g.fixed out)
  exact out ((injective g h v a u b ht r).symm ▸ hx.1)

end Relative
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
