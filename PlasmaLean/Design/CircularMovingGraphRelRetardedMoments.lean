/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedLight

/-! # Joint continuity of compactly supported kinetic moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

variable {T : ℝ} {f : ℝ → Total} {C : Set (ℝ × Point)} {φ : Ray → Weight}

def Family (φ : Ray → Weight) : Prop :=
  ∀ i, Continuous (fun x : Ray × ℝ × Point => φ x.1 i x.2)

theorem Family.fixed (c : Family φ) (w : Ray) (i : Fin 6) : Continuous (φ w i) :=
  (c i).comp (continuous_const.prodMk continuous_id)

/-- The joint continuity needed to interchange angle and time on a stopped pulse. -/
theorem Family.moments (c : Family φ) (hf : Continuous f)
    (cp : IsCompact C) (s : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, (t,z.1,z.2.2) ∉ C → f t z = 0) :
    ContinuousOn (fun x : Ray × ℝ => moment (φ x.1) x.2 (f x.2)) (univ ×ˢ Icc 0 T) := by
  let U := (univ : Set Ray) ×ˢ Icc (0:ℝ) T
  let D := Icc (0:ℝ) T ×ˢ (Prod.snd '' C)
  have cd : IsCompact D := isCompact_Icc.prod (cp.image continuous_snd)
  choose d bd using fun i => (isCompact_univ.prod cd).exists_bound_of_continuousOn
    (c i).continuousOn
  have sup (t) (ht : t ∈ Icc 0 T) (v) (hv : v ∈ Icc 0 T) :
      ∀ᵐ z ∂ν, (v,z.1,z.2.2) ∉ D → f t z = 0 := by
    filter_upwards [s t ht] with z hz h
    exact hz (fun j => h ⟨hv,_,j,rfl⟩)
  have bound (x : Ray × ℝ) {g : Phase → ℝ}
      (j : ∀ᵐ z ∂ν, (x.2,z.1,z.2.2) ∉ D → g z = 0) :
      ∀ᵐ z ∂ν, ‖g z * eval (φ x.1) x.2 z‖ ≤ ‖g z‖ * ‖d‖ := by
    filter_upwards [j] with z h
    by_cases l : (x.2,z.1,z.2.2) ∈ D
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((bd z.2.1 (x.1,x.2,z.1,z.2.2) ⟨mem_univ _,l⟩).trans
          ((le_abs_self _).trans (norm_le_pi_norm d z.2.1))) (norm_nonneg _)
    simp [h l]
  intro y hy
  have i (x : Ray × ℝ) (hx : x ∈ U) (t) (ht : t ∈ Icc 0 T) :=
    moment_int (c.fixed x.1) cd (sup t ht x.2 hx.2)
  have k : Tendsto (fun x : Ray × ℝ => moment (φ x.1) x.2 (f y.2)) (𝓝[U] y)
      (𝓝 (moment (φ y.1) y.2 (f y.2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖f y.2 z‖ * ‖d‖)
      (mem_of_superset self_mem_nhdsWithin
        (fun x hx => (i x hx _ hy.2).aestronglyMeasurable))
      (mem_of_superset self_mem_nhdsWithin
        (fun x hx => bound x (sup y.2 hy.2 _ hx.2)))
      ((L1.integrable_coeFn _).norm.mul_const _) ?_
    filter_upwards with z
    have a : Continuous (fun x : Ray × ℝ => f y.2 z * eval (φ x.1) x.2 z) :=
      continuous_const.mul ((c z.2.1).comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
    exact a.continuousWithinAt
  have j : Tendsto (fun x : Ray × ℝ => moment (φ x.1) x.2 (f x.2) -
      moment (φ x.1) x.2 (f y.2)) (𝓝[U] y) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have l : Tendsto (fun x : Ray × ℝ => ‖f x.2 - f y.2‖ * ‖d‖) (𝓝[U] y) (𝓝 0) := by
      have z : Continuous (fun x : Ray × ℝ => ‖f x.2 - f y.2‖ * ‖d‖) :=
        ((hf.comp continuous_snd).sub continuous_const).norm.mul continuous_const
      have w := z.continuousWithinAt (x := y) (s := U)
      unfold ContinuousWithinAt at w
      simpa using w
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ l
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [moment,moment,← integral_sub (i x hx _ hx.2) (i x hx _ hy.2),
      L1.norm_eq_integral_norm,← integral_mul_const]
    apply norm_integral_le_of_norm_le ((L1.integrable_coeFn _).norm.mul_const _)
    have e₀ := bound x (g := fun z => f x.2 z - f y.2 z) (by
      filter_upwards [sup _ hx.2 _ hx.2,sup _ hy.2 _ hx.2] with z a b h
      rw [a h,b h,sub_zero])
    filter_upwards [e₀,Lp.coeFn_sub (f x.2) (f y.2)] with z a b
    simpa only [b,Pi.sub_apply,sub_mul] using a
  simpa [ContinuousWithinAt,U] using j.add k

end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
