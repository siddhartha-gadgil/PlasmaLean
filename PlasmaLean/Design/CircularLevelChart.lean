/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLevelTime

/-! # Bi-Lipschitz equivalence of transverse potentials -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology
open Fields Forms Contract
open scoped RealInnerProductSpace


variable {F G : ℝ × ℝ → ℝ} {C D : NNReal} {V : ℝ × ℝ} {b c : ℝ}

theorem RisesAlong.unique (h : RisesAlong F V b) (pb : 0 < b)
    {q : ℝ × ℝ} {t : ℝ} (eq : F (q+t • V) = F q) : q+t • V = q := by
  have d := h.bound q t 0
  rw [zero_smul,add_zero,eq,dist_self] at d
  have z := dist_le_zero.mp (nonpos_of_mul_nonpos_left d pb)
  simp [z]

theorem RisesAlong.inverse (h : RisesAlong F V b) (pb : 0 < b)
    {T U : ℝ × ℝ → ℝ} (hit : ∀ q, G (q+T q • V) = F q)
    (back : ∀ q, F (q+U q • V) = G q) (q : ℝ × ℝ) :
    q+T q • V+U (q+T q • V) • V = q := by
  rw [add_assoc,← add_smul]
  apply h.unique pb
  rw [add_smul,← add_assoc,back,hit]

theorem RisesAlong.chart (h : RisesAlong F V b) (pb : 0 < b)
    (g : RisesAlong G V c) (pc : 0 < c) (lf : LipschitzWith C F) (lg : LipschitzWith D G) :
    ∃ (H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (M N : NNReal), LipschitzWith M H ∧
      LipschitzWith N H.symm ∧ (∀ q, G (H q) = F q) ∧
      (∀ q, ∃ t : ℝ, H q = q+t • V) ∧
      ∀ (a : ℝ × ℝ) (m : ℝ), (∀ q, F (q+a) = F q+m) →
        (∀ q, G (q+a) = G q+m) → ∀ q, H (q+a) = H q+a := by
  choose T hit using fun q => g.hit pc lg.continuous q (F q)
  choose U back using fun q => h.hit pb lf.continuous q (G q)
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight V
  have l := LipschitzWith.id.add (L.lipschitzWith.comp (g.time_lipschitz pc lg lf hit))
  have r := LipschitzWith.id.add (L.lipschitzWith.comp (h.time_lipschitz pb lf lg back))
  let H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun q => q+T q • V
      invFun := fun q => q+U q • V
      left_inv := h.inverse pb hit back
      right_inv := g.inverse pc back hit
      continuous_toFun := l.continuous
      continuous_invFun := r.continuous }
  refine ⟨H,_,_,l,r,hit,fun q => ⟨T q,rfl⟩,?_⟩
  intro a m fa ga q
  change q+a+T (q+a) • V = q+T q • V+a
  rw [add_right_comm q (T q • V)]
  have d := g.bound (q+a) (T (q+a)) (T q)
  rw [hit,fa,add_right_comm q a,ga,hit,dist_self] at d
  rw [dist_le_zero.mp (nonpos_of_mul_nonpos_left d pc)]

end PlasmaLean.Circular.Construction.Flow
