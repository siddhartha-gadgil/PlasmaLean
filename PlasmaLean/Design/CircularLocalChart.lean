/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCellContact
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Straightening a regular defining function near a point -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Lorentz

open Filter Topology

/-- Move along a transverse direction so that one coordinate equals the defining
function. The derivative is invertible and the local inverse is Lipschitz. -/
theorem regular_chart {r : Vec3 → ℝ} {x : Vec3} (hr : ContDiffAt ℝ 1 r x)
    (reg : fderiv ℝ r x ≠ 0) :
    ∃ (i : Fin 3) (F G : Vec3 → Vec3) (K : NNReal),
      (∀ y, F y i = r y) ∧ ContinuousAt F x ∧ (∀ᶠ y in 𝓝 x, G (F y) = y) ∧
      (∀ᶠ z in 𝓝 (F x), F (G z) = z) ∧ ∃ s ∈ 𝓝 (F x), LipschitzOnWith K G s := by
  let R := fderiv ℝ r x
  obtain ⟨v,hv⟩ : ∃ v, R v ≠ 0 := by
    by_contra! h
    exact reg (ContinuousLinearMap.ext h)
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (by rw [show v = 0 from funext h, map_zero])
  let u := (v i)⁻¹ • v
  have ui : u i = 1 := by simp [u,hi]
  have ru : R u ≠ 0 := by simp [u,hi,hv]
  let F := fun y : Vec3 => y + (r y - y i) • u
  let L := ContinuousLinearMap.id ℝ Vec3 + (R - ContinuousLinearMap.proj i).smulRight u
  have inj : Function.Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    change y + (R y - y i) • u = 0 at hy
    have ry : R y = 0 := by
      have h := congrFun hy i
      simp [ui] at h
      linarith
    have h := congrArg R hy
    simp [map_add,ry,ru] at h
    simpa [ry,h] using hy
  let e := (LinearEquiv.ofBijective L.toLinearMap
    ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  have cf : ContDiffAt ℝ 1 F x := by
    unfold F
    fun_prop
  have df : HasFDerivAt F (e : Vec3 →L[ℝ] Vec3) x :=
    (hasFDerivAt_id x).add ((((hr.differentiableAt one_ne_zero).hasFDerivAt).sub
      (hasFDerivAt_apply i x)).smul_const u)
  have strict := cf.hasStrictFDerivAt df one_ne_zero
  obtain ⟨K,s,hs,lip⟩ := (cf.to_localInverse df one_ne_zero).exists_lipschitzOnWith
  refine ⟨i,F,cf.localInverse df one_ne_zero,K,?_,cf.continuousAt,
    strict.eventually_left_inverse,strict.eventually_right_inverse,s,hs,lip⟩
  intro y
  simp [F,ui]

end PlasmaLean.Circular.Lorentz
