/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelJumpSpecies

/-! # Six angular jumps on phase density spaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelJump
open Fields MeasureTheory Set Filter Topology WaveZone Bath
open scoped ENNReal RealInnerProductSpace

def reverse : Turn ≃ Turn where
  toFun k := (k.1,!k.2)
  invFun k := (k.1,!k.2)
  left_inv := by intro k; simp
  right_inv := by intro k; simp

theorem opposite (b : ℝ) (k : Turn) (x : Space) :
    Bath.turn b (reverse k) (Bath.turn b k x) = x := by
  rcases k with ⟨i,r⟩
  ext j
  have e (l : Fin 3) := congrArg (fun s => s * x l) (Real.sin_sq_add_cos_sq b)
  fin_cases i <;> cases r <;> fin_cases j <;> simp [reverse,Bath.turn] <;> linarith [e 0,e 1,e 2]

theorem radial_inverse (β : ℝ → ℝ) (k : Turn) (x : Space) :
    radialTurn β (reverse k) (radialTurn β k x) = x := by
  rw [radialTurn,radial_norm]
  exact opposite _ _ _

namespace Law
variable {P : Type} [MeasurableSpace P] {μ : Measure P} [SFinite μ]
    (Y : Law μ)

def Paired : Prop := ∀ k x, Y.run (reverse k) (Y.run k x) = x

theorem Paired.pull_inverse {Y : Law μ} (a : Y.Paired)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Density μ p) (k : Turn) :
    Y.pull p k (Y.pull p (reverse k) u) = u := by
  apply Lp.ext
  filter_upwards [Y.pull_ae p k (Y.pull p (reverse k) u),
    (Y.mp k).quasiMeasurePreserving.ae (Y.pull_ae p (reverse k) u)] with z h j
  rw [h,Function.comp_apply,j,Function.comp_apply]
  simp [phase,a k z.2]

theorem Paired.symmetric {Y : Law μ} (a : Y.Paired)
    (u v : PhaseL2 μ) : ⟪Y.mix 2 u,v⟫ = ⟪u,Y.mix 2 v⟫ := by
  rw [mix_apply,mix_apply,sum_inner,inner_sum,← Equiv.sum_comp reverse
    (fun k => ⟪u,(1/6:ℝ) • Y.pull 2 k v⟫)]
  apply Finset.sum_congr rfl
  intro k _
  have e := (Y.pull 2 k).inner_map_map u (Y.pull 2 (reverse k) v)
  rw [a.pull_inverse] at e
  rw [real_inner_smul_left,real_inner_smul_right,e]

theorem mix_inner (u v : PhaseL2 μ) :
    ⟪Y.mix 2 u,v⟫ = (1/6:ℝ) * ∑ k, ⟪Y.pull 2 k u,v⟫ := by
  rw [mix_apply,sum_inner,Finset.mul_sum]
  simp_rw [real_inner_smul_left]

theorem drift (u v : PhaseL2 μ) :
    ∑ k, ‖Y.pull 2 k u - v‖^2 = 6*‖u‖^2 - 12*⟪Y.mix 2 u,v⟫ + 6*‖v‖^2 := by
  rw [mix_inner]
  simp only [norm_sub_sq_real,LinearIsometry.norm_map,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    show Fintype.card Turn = 6 by simp [Turn],nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem variance (u : PhaseL2 μ) :
    ‖u‖^2 - ‖Y.mix 2 u‖^2 = (1/6:ℝ) * ∑ k, ‖Y.pull 2 k u - Y.mix 2 u‖^2 := by
  rw [drift,real_inner_self_eq_norm_sq]
  ring

theorem dissipation (δ : ℝ) (u : PhaseL2 μ) :
    -⟪Y.generator 2 δ u,u⟫ = (1/(12*δ)) * ∑ k, ‖Y.pull 2 k u - u‖^2 := by
  change -⟪δ⁻¹ • (Y.mix 2 u - u),u⟫ = _
  rw [drift,real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,one_div,mul_inv_rev]
  ring

end Law

theorem single_paired {ν : ℝ → ℝ} (h : Measurable ν) (δ : ℝ) :
    (single h δ).Paired := radial_inverse _

theorem multi_paired {ι : Type} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    {ν : ι → ℝ → ℝ} (h : ∀ i, Measurable (ν i)) (δ : ℝ) :
    (multi h δ).Paired := by
  rintro k ⟨i,x⟩
  exact Prod.ext rfl (radial_inverse _ _ _)

end PlasmaLean.Circular.Construction.Flow.Persist.RelJump
