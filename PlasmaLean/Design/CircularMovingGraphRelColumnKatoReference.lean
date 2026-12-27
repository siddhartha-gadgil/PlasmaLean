/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoActual

/-! # Fixed-width convex tests for the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {T : ℝ} {K : Set Y} {φ : ℝ × ℝ → ℝ} {ρ : Space → ℝ} {W : ℝ × Space → ℝ}

def reference (W : ℝ × Space → ℝ) (t : ℝ) (x : Y) := W (t,x.2)

def tensor (φ : ℝ × ℝ → ℝ) (ρ : Space → ℝ) (t : ℝ) (x : Y) := φ (t,x.1) * ρ x.2

theorem reference_one (w : ContDiff ℝ 1 W) :
    ContDiff ℝ 1 (Function.uncurry (reference W)) :=
  w.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))

theorem reference_action (w : ContDiff ℝ 1 W) (t : ℝ) (x v : Y) :
    dt (reference W) t x + fderiv ℝ (reference W t) x v = fderiv ℝ W (t,x.2) (1,v.2) := by
  have a := (w.differentiable one_ne_zero (t,x.2)).hasFDerivAt
  have b : dt (reference W) t x = fderiv ℝ W (t,x.2) (1,0) :=
    (a.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x.2))).deriv
  have g := (hasFDerivAt_const (𝕜:=ℝ) t x).prodMk
    (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt
  have c : fderiv ℝ (reference W t) x v = fderiv ℝ W (t,x.2) (0,v.2) := by
    exact DFunLike.congr_fun (a.comp x g).fderiv v
  rw [b,c,← map_add]
  simp

theorem probe_tensor {Z L b : ℝ} (p : ContDiff ℝ 1 φ) (n : ∀ x, 0 ≤ φ x)
    (off : ∀ t z, Z < |z| → φ (t,z) = 0)
    (c : ContDiff ℝ 1 ρ) (m : ∀ y, 0 ≤ ρ y)
    (r : ∀ x y, ‖x‖ = ‖y‖ → ρ x = ρ y)
    (lo : ∀ y, ‖y‖ < 2*b → ρ y = 0) (hi : ∀ y, L < ‖y‖ → ρ y = 0) :
    ∃ K : Set Y, Probe T K (tensor φ ρ) ∧ ∀ x ∈ K, 2*b ≤ ‖x.2‖ := by
  let K := (closedBall (0:ℝ) Z ×ˢ (closedBall (0:Space) L ∩ {x | 2*b ≤ ‖x‖}))
  have k : IsCompact K := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))
  refine ⟨K,⟨?_,k,?_,fun t _ x => mul_nonneg (n _) (m _),?_⟩,fun _ h => h.2.2⟩
  · exact (p.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).mul
      (c.comp (contDiff_snd.comp contDiff_snd))
  · intro t x hx
    simp only [K,mem_prod,mem_closedBall,dist_zero_right,Real.norm_eq_abs,mem_inter_iff,
      mem_ofPred_eq] at hx
    by_cases u : |x.1| ≤ Z
    · by_cases v : ‖x.2‖ ≤ L
      · have a : ‖x.2‖ < 2*b := lt_of_not_ge (fun d => hx ⟨u,v,d⟩)
        simp [tensor,lo _ a]
      simp [tensor,hi _ (lt_of_not_ge v)]
    simp [tensor,off t _ (lt_of_not_ge u)]
  · intro t z x y h
    simp [tensor,r _ _ h]

theorem tensor_action (p : ContDiff ℝ 1 φ) (c : ContDiff ℝ 1 ρ) (t : ℝ) (x v : Y) :
    dt (tensor φ ρ) t x + fderiv ℝ (tensor φ ρ t) x v =
    fderiv ℝ φ (t,x.1) (1,v.1) * ρ x.2 + φ (t,x.1) * fderiv ℝ ρ x.2 v.2 := by
  have a := (p.differentiable one_ne_zero (t,x.1)).hasFDerivAt
  have b : dt (tensor φ ρ) t x = fderiv ℝ φ (t,x.1) (1,0) * ρ x.2 :=
    ((a.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x.1))).mul_const _).deriv
  have g := (hasFDerivAt_const (𝕜:=ℝ) t x).prodMk
    (ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt
  have h := ((c.differentiable one_ne_zero x.2).hasFDerivAt.comp x
    (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt)
  have j : fderiv ℝ (tensor φ ρ t) x v =
      φ (t,x.1) * fderiv ℝ ρ x.2 v.2 + ρ x.2 * fderiv ℝ φ (t,x.1) (0,v.1) :=
    DFunLike.congr_fun ((a.comp x g).mul h).fderiv v
  have q : fderiv ℝ φ (t,x.1) (1,v.1) =
      fderiv ℝ φ (t,x.1) (1,0) + fderiv ℝ φ (t,x.1) (0,v.1) := by
    rw [← map_add]
    simp
  rw [b,j,q]
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
