/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Quotient

/-! # Combining shape variations and finitely many adjustable currents -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology

variable {X H Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Incident field added by a vector of signed current adjustments. -/
def currents {ι : Type*} [Fintype ι] (v : ι → H) : (ι → ℝ) →L[ℝ] H :=
  ∑ i, (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).smulRight (v i)

theorem currents_apply {ι : Type*} [Fintype ι] (v : ι → H) (b : ι → ℝ) :
    currents v b = ∑ i, b i • v i := by
  simp [currents]

/-- The shape variable is already restricted to a complement of the kernel.
Solve in the quotient first, then solve in the range of the shape derivative. -/
theorem block_bijective (L : X →L[ℝ] Y) (D : H →L[ℝ] Y) (t : Finset H)
    (inj : Function.Injective L)
    (ind : LinearIndependent ℝ (fun i : ↥t => L.range.mkQ (D i)))
    (sp : Submodule.span ℝ ((L.range.mkQ ∘ D) '' (↑t : Set H)) = ⊤) :
    Function.Bijective (L.coprod (D.comp (currents (fun i : ↥t => (i : H))))) := by
  let J := currents (fun i : ↥t => (i : H))
  let q := L.range.mkQ
  have formula (b : ↥t → ℝ) : q (D (J b)) = ∑ i, b i • q (D i) := by
    simp only [J,currents_apply,map_sum,map_smul]
  have kill (x : X) : q (L x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩
  constructor
  · rintro ⟨x,a⟩ ⟨y,b⟩ h
    change L x + D (J a) = L y + D (J b) at h
    have k := congrArg q h
    rw [map_add,map_add,kill,kill,zero_add,zero_add] at k
    have e : a = b := by
      have z : ∑ i, (a - b) i • q (D i) = 0 := by
        rw [← formula,map_sub,map_sub,map_sub,k,sub_self]
      exact funext fun i => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp ind (a-b) z i)
    subst b
    exact Prod.ext (inj (add_right_cancel h)) rfl
  intro y
  have eq : range (fun i : ↥t => q (D i)) = (q ∘ D) '' (↑t : Set H) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i,i.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  let basis := Module.Basis.mk ind (by rw [eq,sp])
  let b : ↥t → ℝ := fun i => basis.repr (q y) i
  have e : q y = q (D (J b)) := by
    rw [formula]
    simpa only [basis,Module.Basis.coe_mk,b] using (basis.sum_repr (q y)).symm
  obtain ⟨x,hx⟩ := (Submodule.Quotient.eq L.range).mp e
  refine ⟨(x,b),?_⟩
  change L x + D (J b) = y
  rw [show L x = y - D (J b) from hx,sub_add_cancel]

end PlasmaLean.Circular.CoilControl
