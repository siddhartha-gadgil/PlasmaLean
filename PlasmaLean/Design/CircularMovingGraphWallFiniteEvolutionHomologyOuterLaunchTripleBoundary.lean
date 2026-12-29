/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchTripleHull

/-! # Arbitrary histories of congruent surfaces on both plasma interfaces -/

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

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ} {T : ℝ → Plane → Space}


open Triple

include u

omit u in
theorem outer_rigid (a : Solution v H W μ p q ρ σ γ m I)
    (r : I ∈ 𝓝[>] (0:ℝ)) (b : Rigid (frontier (core v.S v.w)) m.gap) :
    Rigid (frontier (core v.S v.w)) m.shell := by
  filter_upwards [r,b] with t ht k
  obtain ⟨P,j,l⟩ := k
  exact ⟨P,j,(shell_image v.dom.oi v.dom.oo v.nested (a.motion.shellImage t ht)).trans l⟩

/-- No regularity is required of the realizing isometries. Each
positive time may use a different witness with independent labels. -/
theorem outer_covered (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (b : Rigid (frontier (core v.S v.w)) m.gap) :
    ∃! w, Covered (frontier (core v.S v.w)) (Material.velocity m.shell 0) w := by
  have d : EqOn (acceleration m.shell 0) 0 (frontier (core v.S v.w)) := by
    rw [← Faces.last u,← u.last]
    rintro _ ⟨y,rfl⟩
    exact outer_acceleration u a h hm y
  obtain ⟨k,j⟩ := compact_face u
  obtain ⟨w,g⟩ := (outer_rigid a r b).covered a.launch.2.1 k j a.motion.shell d
  exact ⟨w,g,fun _ l => l.unique g k⟩

theorem inner_covered (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (b : Rigid (frontier (core v.R v.z)) m.gap) :
    ∃! w, Covered (frontier (core v.R v.z)) (Material.velocity m.inner 0) w := by
  rw [← Faces.first u] at b ⊢
  have d : EqOn (acceleration m.inner 0) 0 (range (Forms.torusMap v.R v.z)) :=
    (start_acceleration u a h hm).1.mono ((Faces.first u).subset.trans frontier_subset_closure)
  have i : Rigid (range (Forms.torusMap v.R v.z)) m.inner := by
    filter_upwards [r,b] with t ht l
    obtain ⟨P,j,k⟩ := l
    exact ⟨P,j,(MotionOn.face_images u a.motion ht).1.trans k⟩
  have k := v.dom.inner.periodicTorus.isCompact_range_torusMap
  obtain ⟨w,g⟩ := i.covered a.launch.1 k (range_nonempty _) a.motion.inner d
  exact ⟨w,g,fun _ l => l.unique g k⟩

theorem rigid_level_hull (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (b : Rigid (frontier (core v.S v.w)) m.gap) :
    ∃ w, closure (convexHull ℝ
      (frontier (core v.S v.w) ∩ {x | Material.velocity m.shell 0 x = w})) =
        closure (convexHull ℝ (frontier (core v.S v.w))) := by
  obtain ⟨w,g,_⟩ := outer_covered u a h r hm b
  exact ⟨w,g.hull⟩

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
