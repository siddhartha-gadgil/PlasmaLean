/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularReachable

/-! # Limits of surface gradients and pointwise pressure balance -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
variable {c C D r ε : ℝ} {q : ℝ × ℝ}

variable {R : ℝ} {L : NNReal} {P : ℝ × ℝ →L[ℝ] ℝ}

variable {K B : ℝ × ℝ → Space} {t : ℝ}

theorem surfaceGrad_limit {x : ℕ → ℝ × ℝ} (tx : Tendsto x atTop (𝓝 q))
    (dp : Tendsto (fun n => fderiv ℝ F (x n)) atTop (𝓝 P))
    (ck : Continuous (fderiv ℝ K)) (hi : Function.Injective (fderiv ℝ K q)) :
    Tendsto (fun n => surfaceGrad K F (x n)) atTop (𝓝 (surfaceGrad K P q)) := by
  have lk := (ck.tendsto q).comp tx
  have A := ((ContinuousLinearMap.apply ℝ Space ((1,0) : ℝ × ℝ)).continuous.tendsto _).comp lk
  have B := ((ContinuousLinearMap.apply ℝ Space ((0,1) : ℝ × ℝ)).continuous.tendsto _).comp lk
  have u := ((ContinuousLinearMap.apply ℝ ℝ ((1,0) : ℝ × ℝ)).continuous.tendsto _).comp dp
  have v := ((ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)).continuous.tendsto _).comp dp
  have a := A.inner (𝕜 := ℝ) A
  have b := A.inner (𝕜 := ℝ) B
  have c := B.inner (𝕜 := ℝ) B
  have den := (a.mul c).sub (b.pow 2)
  have hn := (surface_gram_pos hi).ne'
  unfold surfaceGrad
  rw [P.hasFDerivAt.fderiv]
  exact ((((c.mul u).sub (b.mul v)).div den hn).smul A).add
    ((((a.mul v).sub (b.mul u)).div den hn).smul B)

theorem Reachable.balance (r : Reachable F q P) (ck : Continuous (fderiv ℝ K))
    (hi : Function.Injective (fderiv ℝ K q)) (cb : Continuous B)
    (law : ∀ x, DifferentiableAt ℝ F x → ‖surfaceGrad K F x‖^2 = ‖B x‖^2 + 2*t) :
    ‖surfaceGrad K P q‖^2 = ‖B q‖^2 + 2*t := by
  obtain ⟨x,dx,tx,dp⟩ := r
  apply tendsto_nhds_unique ((surfaceGrad_limit tx dp ck hi).norm.pow 2)
  exact ((((cb.tendsto q).comp tx).norm.pow 2).add_const (2*t)).congr'
    (Eventually.of_forall fun n => (law (x n) (dx n)).symm)

theorem selected_gradient (ck : Continuous (fderiv ℝ K))
    (hi : ∀ q, Function.Injective (fderiv ℝ K q)) (cb : Continuous B)
    (kx : ∀ x u, K (x+2*π,u) = K (x,u)) (kt : ∀ x u, K (x,u+2*π) = K (x,u))
    (lf : LipschitzWith L F) {m : ℝ}
    (fx : ∀ x u, F (x+2*π,u) = F (x,u)) (ft : ∀ x u, F (x,u+2*π) = F (x,u)+m)
    (law : ∀ x, DifferentiableAt ℝ F x → ‖surfaceGrad K F x‖^2 = ‖B x‖^2 + 2*t) :
    ∃ Y : ℝ × ℝ → Space, (∀ x u, Y (x+2*π,u) = Y (x,u)) ∧
      (∀ x u, Y (x,u+2*π) = Y (x,u)) ∧ ∀ q, ∃ P : ℝ × ℝ →L[ℝ] ℝ,
        Reachable F q P ∧ Y q = surfaceGrad K P q ∧ ‖Y q‖^2 = ‖B q‖^2 + 2*t := by
  obtain ⟨J,r,jx,jt⟩ := reachable_periodic lf fx ft
  let Y := fun q => surfaceGrad K (J q) q
  refine ⟨Y,?_,?_,fun q => ⟨J q,r q,rfl,(r q).balance ck (hi q) cb law⟩⟩
  · intro x u
    have e := fderiv_comp_add_right (𝕜 := ℝ) (f := K) (x := (x,u)) (2*π,0)
    have k : (fun q => K (q+(2*π,0))) = K := by funext ⟨a,b⟩; simp [kx]
    rw [k] at e
    simp only [Prod.mk_add_mk,add_zero] at e
    unfold Y surfaceGrad
    rw [jx,← e,(J (x,u)).hasFDerivAt.fderiv,(J (x,u)).hasFDerivAt.fderiv]
  intro x u
  have e := fderiv_comp_add_right (𝕜 := ℝ) (f := K) (x := (x,u)) (0,2*π)
  have k : (fun q => K (q+(0,2*π))) = K := by funext ⟨a,b⟩; simp [kt]
  rw [k] at e
  simp only [Prod.mk_add_mk,add_zero] at e
  unfold Y surfaceGrad
  rw [jt,← e,(J (x,u)).hasFDerivAt.fderiv,(J (x,u)).hasFDerivAt.fderiv]

end PlasmaLean.Circular.Construction.Flow
