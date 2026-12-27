/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCausalRecovery

/-! # Causal time smoothing of traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped Convolution
open scoped RealInnerProductSpace ContDiff

open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species
open Translate
variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {α a b κ : ℝ}

variable {ks : ℕ → ℝ} {S : Set Y} {v : Y → Y}

theorem start_regular (i : Fin 6) (pa : 0 < a) (pb : 0 < b) :
    ContDiff ℝ ∞ (averagedStart l r₀ Z i a b) := by
  unfold averagedStart
  simp_rw [seed_start l r₀ Z i pa pb]
  exact sweep_smooth (seedProfile_local l r₀ Z i) (rectangle_smooth _ _) (rectangle_compact pa pb)

theorem density_recovery (i : Fin 6) (pa : 0 < a) (pb : 0 < b) (p : ∀ n, 0 < ks n)
    (lim : Tendsto ks atTop (𝓝 0)) (k : IsCompact S) :
    Recovers T S (fun n => profile r i a b (ks n)) (averaged r i a b) :=
  patch_recovery (confined_average r i pa pb)
    (start_regular (l:=l) (r₀:=r₀) (Z:=Z) i pa pb).continuous k p lim
    (fun _ _ _ _ _ => rfl)

theorem time_recovery (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (i : Fin 6) (law : ∀ s, 0 < s → angle i s = α / s^3)
    (pa : 0 < a) (pb : 0 < b) (p : ∀ n, 0 < ks n)
    (lim : Tendsto ks atTop (𝓝 0)) (k : IsCompact S) (low : ∀ y ∈ S, 2*b ≤ ‖y.2‖) :
    Recovers T S (fun n t y => deriv (fun s => profile r i a b (ks n) s y) t)
      (activity r Q i α a b) :=
  patch_recovery (confined_activity r src i α pa pb) (continuous_const (y:=(0:ℝ))) k p lim
    (fun n _ ht y hy => profile_deriv r src i law pa pb (p n) y (low y hy)
      (Ioc_subset_Icc_self ht))

theorem first_recovery (i : Fin 6) (pa : 0 < a) (pb : 0 < b) (p : ∀ n, 0 < ks n)
    (lim : Tendsto ks atTop (𝓝 0)) (k : IsCompact S) (hv : Continuous v) :
    Recovers T S (fun n t y => fderiv ℝ (profile r i a b (ks n) t) y (v y))
      (fun t y => fderiv ℝ (averaged r i a b t) y (v y)) :=
  patch_recovery ((confined_phase r i).first (rectangle_smooth _ _) (rectangle_compact pa pb)
    (species_local r i) (Confined.spatial hv))
    (((start_regular (l:=l) (r₀:=r₀) (Z:=Z) i pa pb).continuous_fderiv (by simp)).clm_apply hv)
    k p lim (fun n t _ y _ => profile_spatial r i pa pb (p n) t y (v y))

theorem apply_second {k : Y → ℝ} (c : ContDiff ℝ ∞ k) (x v w : Y) :
    fderiv ℝ (fun y => fderiv ℝ k y v) x w = fderiv ℝ (fderiv ℝ k) x w v := by
  have d := ((c.fderiv_right (by simp) : ContDiff ℝ 1 (fderiv ℝ k)).differentiable one_ne_zero
    x).hasFDerivAt
  have u := d.clm_apply (hasFDerivAt_const v x (𝕜:=ℝ))
  rw [u.fderiv]
  simp

theorem smooth_slice (i : Fin 6) (pa : 0 < a) (pb : 0 < b) (p : 0 < κ) (t : ℝ) :
    ContDiff ℝ ∞ (profile r i a b κ t) :=
  (profile_smooth r i pa pb p).comp (f:=fun y : Y => (t,y)) (contDiff_const.prodMk contDiff_id)

theorem profile_second (i : Fin 6) (pa : 0 < a) (pb : 0 < b) (p : 0 < κ)
    (t : ℝ) (y v w : Y) :
    fderiv ℝ (fderiv ℝ (profile r i a b κ t)) y w v =
      smooth T (fderiv ℝ (fderiv ℝ (averagedStart l r₀ Z i a b)) y w v)
        (fun s => fderiv ℝ (fderiv ℝ (averaged r i a b s)) y w v) κ t := by
  have m := rectangle_smooth a b
  have k := rectangle_compact pa pb
  have f : averagedStart l r₀ Z i a b = sweep (seedProfile l r₀ Z i) (rectangle a b) :=
    funext (seed_start l r₀ Z i pa pb)
  let G := fun z => fderiv ℝ (rectangle a b) z v
  have cg : ContDiff ℝ ∞ G := (m.fderiv_right (by simp)).clm_apply contDiff_const
  have sg : HasCompactSupport G := by
    refine HasCompactSupport.intro (k.fderiv ℝ).isCompact ?_
    intro z hz
    simp [G,image_eq_zero_of_notMem_tsupport hz]
  rw [← apply_second (smooth_slice r i pa pb p t)]
  simp_rw [fun x => profile_spatial r i pa pb p t x v,f,averaged,
    sweep_deriv (seedProfile_local l r₀ Z i) m k,fun s => sweep_deriv (species_local r i s) m k,
    sweep_second (seedProfile_local l r₀ Z i) m k,fun s => sweep_second (species_local r i s) m k]
  have h := spatial_deriv (joint_local r i) p cg sg t y w
  unfold G at h
  simp_rw [fun z => apply_second m z v w] at h
  exact h

theorem second_recovery (i : Fin 6) (pa : 0 < a) (pb : 0 < b) (p : ∀ n, 0 < ks n)
    (lim : Tendsto ks atTop (𝓝 0)) (k : IsCompact S) (hv : Continuous v) :
    Recovers T S (fun n t y => fderiv ℝ (fderiv ℝ (profile r i a b (ks n) t)) y (v y) (v y))
      (fun t y => fderiv ℝ (fderiv ℝ (averaged r i a b t)) y (v y) (v y)) := by
  have m := start_regular (l:=l) (r₀:=r₀) (Z:=Z) i pa pb
  exact patch_recovery ((confined_phase r i).second (rectangle_smooth _ _) (rectangle_compact pa pb)
    (species_local r i) hv)
    ((((m.fderiv_right (m:=1) (by simp)).continuous_fderiv one_ne_zero).clm_apply hv).clm_apply hv)
    k p lim (fun n t _ y _ => profile_second r i pa pb (p n) t y (v y) (v y))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
