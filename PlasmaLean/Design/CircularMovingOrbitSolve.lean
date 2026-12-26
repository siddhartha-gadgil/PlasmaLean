/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitBanach

/-! # Uniform dependence of regular solutions on a small deformation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Metric
open scoped ContDiff

variable {E F G X Y Z : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace Presented

/-- A coefficient curve smooth in one Banach presentation acts smoothly
on a second presentation whenever its action preserves the latter. -/
theorem action [CompleteSpace X] [CompleteSpace Y]
    (I : X →L[ℝ] E) (J : Y →L[ℝ] F) (inj : Function.Injective J)
    (M : E →L[ℝ] F →L[ℝ] F)
    (stable : ∀ x y, ∃ z, J z = M (I x) (J y)) :
    ∃ L : X →L[ℝ] Y →L[ℝ] Y, ∀ x y, J (L x y) = M (I x) (J y) := by
  let R := (ContinuousLinearMap.compL ℝ Y F F).flip J
  exact bilinear J inj (R.comp (M.comp I)) stable

/-- Smooth parameter dependence near the identity for a linear equation on
a regular subspace. The ambient inverse need not be a regularity isomorphism
before shrinking the parameter neighborhood. -/
theorem solve [CompleteSpace X] [CompleteSpace Y] [CompleteSpace F]
    (I : X →L[ℝ] E) (J : Y →L[ℝ] F) (inj : Function.Injective J)
    (M : E →L[ℝ] F →L[ℝ] F)
    (stable : ∀ x y, ∃ z, J z = M (I x) (J y))
    (A : Z → X) (b : Z → Y) (s : ContDiffAt ℝ 1 A 0) (t : ContDiffAt ℝ 1 b 0)
    (unit : M (I (A 0)) = ContinuousLinearMap.id ℝ F) :
    ∃ v : Z → Y, ContDiffAt ℝ 1 v 0 ∧
      ∀ᶠ p in 𝓝 (0:Z), ∀ u : F, M (I (A p)) u = J (b p) ↔ u = J (v p) := by
  obtain ⟨L,h⟩ := action I J inj M stable
  have e : L (A 0) = ContinuousLinearMap.id ℝ Y := by
    ext y
    apply inj
    rw [h,unit]
    rfl
  have i : (L (A 0)).IsInvertible := by
    rw [e]; exact ⟨ContinuousLinearEquiv.refl ℝ Y,rfl⟩
  have j : (M (I (A 0))).IsInvertible := by
    rw [unit]; exact ⟨ContinuousLinearEquiv.refl ℝ F,rfl⟩
  have c : ContDiffAt ℝ 1 (fun z => L (A z)) 0 := L.contDiff.contDiffAt.comp _ s
  have d : ContDiffAt ℝ 1 (fun z => M (I (A z))) 0 :=
    (M.comp I).contDiff.contDiffAt.comp _ s
  refine ⟨fun z => (L (A z)).inverse (b z),
    ((i.contDiffAt_map_inverse (n := 1)).comp (f := fun z => L (A z)) (g := fun B : Y →L[ℝ] Y => B.inverse) 0 c).clm_apply t,?_⟩
  filter_upwards [c.continuousAt.eventually i.eventually_nhds,
    d.continuousAt.eventually j.eventually_nhds] with z iz jz u
  have eq : M (I (A z)) (J ((L (A z)).inverse (b z))) = J (b z) := by
    rw [← h,iz.self_apply_inverse]
  exact ⟨fun q => jz.injective (q.trans eq.symm),fun q => by rw [q]; exact eq⟩

/-- A coordinatewise output is bounded in a stronger target as soon as
all inputs produce an element of that target. -/
theorem observation [CompleteSpace X] [CompleteSpace Y] {ι : Type*}
    (L : ι → X →L[ℝ] E) (R : ι → Y →L[ℝ] E)
    (sep : ∀ y z, (∀ i, R i y = R i z) → y = z)
    (h : ∀ x, ∃ y, ∀ i, R i y = L i x) :
    ∃ T : X →L[ℝ] Y, ∀ x i, R i (T x) = L i x := by
  choose f hf using h
  let A : X →ₗ[ℝ] Y := {
    toFun := f
    map_add' := fun x y => sep _ _ (fun i => by rw [map_add,hf,hf,hf,map_add])
    map_smul' := fun t x => sep _ _ (fun i => by simp [hf]) }
  have c : Continuous A := by
    apply A.continuous_of_seq_closed_graph
    intro v x y hv hw
    apply sep
    intro i
    refine tendsto_nhds_unique (((R i).continuous.tendsto _).comp hw) ?_
    change Tendsto (fun j => R i (f (v j))) atTop (𝓝 (R i (f x)))
    simp_rw [hf]
    exact ((L i).continuous.tendsto _).comp hv
  exact ⟨⟨A,c⟩,hf⟩

/-- A uniform small real ball of estimates follows from smooth dependence. -/
theorem uniform_ball {v : X → Y} (c : ContDiffAt ℝ 1 v 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ z ∈ ball 0 r,
      ContDiffAt ℝ 1 v z ∧ ‖v z‖ + ‖fderiv ℝ v z‖ ≤ C := by
  have d : ContinuousAt (fun z => ‖v z‖ + ‖fderiv ℝ v z‖) 0 :=
    c.continuousAt.norm.add ((c.fderiv_right (m := 0) (by simp)).continuousAt.norm)
  let C := ‖v 0‖ + ‖fderiv ℝ v 0‖ + 1
  have e : ∀ᶠ z in 𝓝 (0:X), ContDiffAt ℝ 1 v z ∧ ‖v z‖ + ‖fderiv ℝ v z‖ ≤ C :=
    (c.eventually (by simp)).and (d.eventually (ge_mem_nhds (lt_add_one _)))
  obtain ⟨r,p,h⟩ := Metric.mem_nhds_iff.mp e
  exact ⟨r,C,p,by unfold C; positivity,fun _ m => h m⟩

open Frequency Real

/-- A qualitative modewise trace at a given order automatically yields
a uniform continuous trace map on the whole embedded Banach space. -/
theorem spectral_observation [CompleteSpace X] {s : ℕ} (hs : 4 ≤ s)
    (L : FaceMode → X →L[ℝ] ℝ)
    (h : ∀ x, ∃ y : ScalarModes, ∀ k, realLoad (synthesis s y) k = L k x) :
    ∃ T : X →L[ℝ] ScalarModes, ∀ x k, realLoad (synthesis s (T x)) k = L k x := by
  let A (k : FaceMode) := ((2*π)^2 / R k 0 ^ s) • (lp.evalCLM ℝ (fun _ : FaceMode => ℝ) 2 k)
  have e (k : FaceMode) (y : ScalarModes) : A k y = realLoad (synthesis s y) k := by
    rw [realLoad_synthesis hs]
    change ((2*π)^2 / R k 0 ^ s) * y k = (2*π)^2 * (y k / R k 0 ^ s)
    ring
  have sep (x y : ScalarModes) (g : ∀ k, A k x = A k y) : x = y := by
    apply lp.ext
    funext k
    have p := pow_pos (zero_lt_one.trans_le (one_le k 0)) s
    exact mul_left_cancel₀ (div_ne_zero (sq_pos_of_pos two_pi_pos).ne' p.ne') (g k)
  obtain ⟨T,t⟩ := observation L A sep (by simpa only [e] using h)
  exact ⟨T,by simpa only [e] using t⟩
