/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCausalSpatial
public import PlasmaLean.Design.CircularMovingGraphRelColumnIntegratedSquare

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

def profile (i : Fin 6) (a b κ t : ℝ) (y : Y) :=
  smooth T (averagedStart l r₀ Z i a b y) (fun u => averaged r i a b u y) κ t

theorem profile_initial (i : Fin 6) (a b : ℝ) (p : 0 < κ) (y : Y) :
    profile r i a b κ 0 y = start (lineLaunch l r₀ Z)
      (place i (atCenter b y.2)) (atCenter a y.1) := initial p _ _ _

theorem joint_local (i : Fin 6) :
    LocallyIntegrable (slab T (seedProfile l r₀ Z i) (speciesPhase r i)) volume := by
  obtain ⟨N,u,v⟩ := seedProfile_uniform l r₀
  exact slab_local T (seedProfile_meas ..) (species_meas r i)
    (seedProfile_bound u v Z i) (species_bound r i)

theorem profile_smooth (i : Fin 6) (pa : 0 < a) (pb : 0 < b) (p : 0 < κ) :
    ContDiff ℝ ∞ (Function.uncurry (profile r i a b κ)) := by
  unfold Function.uncurry profile averagedStart
  simp_rw [seed_start l r₀ Z i pa pb]
  exact joint_smooth (joint_local r i) p (rectangle_smooth a b) (rectangle_compact pa pb)

theorem profile_deriv (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (i : Fin 6) (law : ∀ s, 0 < s → angle i s = α / s^3)
    (pa : 0 < a) (pb : 0 < b) (p : 0 < κ) (y : Y) (low : 2*b ≤ ‖y.2‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    deriv (fun s => profile r i a b κ s y) t =
      smooth T 0 (fun s => activity r Q i α a b s y) κ t :=
  derivative (signal_trace r src i law pa pb y low) p ht.2

theorem profile_recovery (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (i : Fin 6) (law : ∀ s, 0 < s → angle i s = α / s^3)
    (pa : 0 < a) (pb : 0 < b) (y : Y) (low : 2*b ≤ ‖y.2‖) :
    Tendsto (fun κ => ∫ t in Ioc 0 T, ‖profile r i a b κ t y - averaged r i a b t y‖)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun κ => ∫ t in Ioc 0 T,
      ‖deriv (fun s => profile r i a b κ s y) t - activity r Q i α a b t y‖)
      (𝓝[>] 0) (𝓝 0) := by
  have j := signal_trace r src i law pa pb y low
  exact ⟨recover (input j) _,rate_limit j⟩

theorem profile_spatial (i : Fin 6) (pa : 0 < a) (pb : 0 < b) (p : 0 < κ)
    (t : ℝ) (y v : Y) :
    fderiv ℝ (profile r i a b κ t) y v =
      smooth T (fderiv ℝ (averagedStart l r₀ Z i a b) y v)
        (fun s => fderiv ℝ (averaged r i a b s) y v) κ t := by
  have m := rectangle_smooth a b
  have k := rectangle_compact pa pb
  have f : averagedStart l r₀ Z i a b = sweep (seedProfile l r₀ Z i) (rectangle a b) :=
    funext (seed_start l r₀ Z i pa pb)
  unfold profile averaged
  simp_rw [f,sweep_deriv (seedProfile_local l r₀ Z i) m k,
    fun s => sweep_deriv (species_local r i s) m k y v]
  exact spatial_deriv (joint_local r i) p m k t y v

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
