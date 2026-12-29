/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterMomentRate

/-! # Twice differentiable moments without a third derivative of the chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace Slip

open Outer.Affine

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


theorem oriented_near (a : Regular R) (p : Oriented R t D) (k : IsCompact (closure D)) :
    ∀ᶠ s in 𝓝 t, Oriented R s D := by
  let Ω := {z : ℝ × Space | 0 < Material.J R z.1 z.2}
  have o : IsOpen Ω := isOpen_lt continuous_const (smooth_J a).continuous
  have i : {t} ×ˢ closure D ⊆ Ω := by
    rintro ⟨s,x⟩ ⟨rfl : s = t,hx⟩
    exact p _ hx
  obtain ⟨U,V,l,_,r,b,h⟩ := generalized_tube_lemma isCompact_singleton k o i
  filter_upwards [l.mem_nhds (r (mem_singleton t))] with s hs
  exact fun x hx => @h (s,x) ⟨hs,b hx⟩

theorem smooth_pull (a : Regular R) (p : 0 < Material.J R t x) (c : ContDiff ℝ 1 φ) :
    ContDiffAt ℝ 1 (fun z : ℝ × Space =>
      fluxPull (R z.1) (φ • spatialVelocity R z.1) z.2) (t,x) := by
  have e : (fun z : ℝ × Space => fluxPull (R z.1) (φ • spatialVelocity R z.1) z.2) =
      fun z : ℝ × Space => Material.J R z.1 z.2 • (Material.F R z.1 z.2).inverse
        (φ (R z.1 z.2) • Material.velocity R z.1 z.2) := by
    funext z
    rw [fluxPull,Pi.smul_apply',spatialVelocity,Function.comp_apply,Homeomorph.symm_apply_apply]
    rfl
  have z : ContDiffAt ℝ 1 (fun z : ℝ × Space => Material.F R z.1 z.2) (t,x) :=
    (smooth_F a).contDiffAt
  have i := invertible p
  have r := (i.contDiffAt_map_inverse (n:=1)).comp (t,x) z
  rw [e]
  exact (smooth_J a).contDiffAt.smul (r.clm_apply
    ((c.comp (a.of_le (by norm_num))).contDiffAt.smul (smooth_velocity a).contDiffAt))

include u

/-- The second time derivative of a shape moment is obtained from the
first derivative of a boundary integral. This avoids any spatial
differentiation of the acceleration. -/
theorem smooth_moment (a : Regular R) (p : Oriented R t (core v.S v.w)) (c : ContDiff ℝ 1 φ) :
    ContDiffAt ℝ 2 (moment (core v.S v.w) R φ) t := by
  let V := fun s => fluxPull (R s) (φ • spatialVelocity R s)
  have h : ∀ᶠ s in 𝓝 t, HasDerivAt (moment (core v.S v.w) R φ) (-movedFlux Ψ o (V s)) s :=
    (oriented_near a p v.dom.co).mono fun _ i => moment_rate u a i c
  apply higher (n:=1) (g:=fun s => -movedFlux Ψ o (V s)) h
  simp_rw [flux_rate u.reg]
  apply ContDiffAt.neg
  apply cell_rate
  intro y
  have j : ContDiff ℝ 1 (movedPoint Ψ o) := by
    rw [u.last]
    exact v.dom.outer.contDiff_torusMap.of_le (by norm_num)
  have i : movedPoint Ψ o y ∈ closure (core v.S v.w) := by
    rw [u.last]
    exact frontier_subset_closure ((Faces.last u).subset (mem_range_self y))
  have d := (smooth_pull a (p _ i) c).comp (t,y)
    (contDiff_fst.prodMk (j.comp contDiff_snd)).contDiffAt
  have b : ContDiff ℝ 1 (movedArea Ψ o) := (u.reg.area_smooth o).of_le (by norm_num)
  have k : ContDiff ℝ 1 (movedNormal Ψ o) := (u.reg.normal_smooth o).of_le (by norm_num)
  exact (b.comp contDiff_snd).contDiffAt.mul (d.inner ℝ (k.comp contDiff_snd).contDiffAt)

end Slip

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
