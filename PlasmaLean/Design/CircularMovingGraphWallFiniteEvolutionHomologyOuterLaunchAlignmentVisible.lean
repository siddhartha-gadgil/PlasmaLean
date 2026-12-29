/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAlignmentHidden

/-! # Only hidden continuous hull symmetries can obstruct translation -/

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

/-- Explicit exceptional geometry, requiring a nontrivial one-parameter
hull symmetry that fails to preserve the whole surface. -/
theorem hidden_rotation (s : ¬ Pose.Visible D) :
    ∃ (A : Space →L[ℝ] Space) (c : Space), Symmetry.Skew A ∧
      Symmetry.Preserves D A c ∧ ∃ t, Symmetry.spin A c t '' D ≠ D := by
  unfold Pose.Visible at s
  push Not at s
  exact s

include u

theorem outer_visible_translation (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (b : Rigid (frontier (core v.S v.w)) m.gap)
    (s : Pose.Visible (frontier (core v.S v.w))) :
    ∃ w, Covered (frontier (core v.S v.w)) (Material.velocity m.shell 0) w ∧
      SecondOrderTranslation (frontier (core v.S v.w)) m.gap w := by
  obtain ⟨w,j,_⟩ := outer_covered u a h r hm b
  have d : EqOn (acceleration m.shell 0) 0 (frontier (core v.S v.w)) := by
    rw [← Faces.last u,← u.last]
    rintro _ ⟨y,rfl⟩
    exact outer_acceleration u a h hm y
  refine ⟨w,j,fun ε p => ?_⟩
  have l := Pose.visible_surface (compact_face u).1 s a.motion.shell a.launch.2.1 d j
    (outer_rigid a r b) p
  filter_upwards [l,r] with t ht i
  rwa [← shell_image v.dom.oi v.dom.oo v.nested (a.motion.shellImage t i)]

theorem inner_visible_translation (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (b : Rigid (frontier (core v.R v.z)) m.gap)
    (s : Pose.Visible (frontier (core v.R v.z))) :
    ∃ w, Covered (frontier (core v.R v.z)) (Material.velocity m.inner 0) w ∧
      SecondOrderTranslation (frontier (core v.R v.z)) m.gap w := by
  obtain ⟨w,j,_⟩ := inner_covered u a h r hm b
  rw [← Faces.first u] at j b s ⊢
  have d : EqOn (acceleration m.inner 0) 0 (range (Forms.torusMap v.R v.z)) :=
    (start_acceleration u a h hm).1.mono ((Faces.first u).subset.trans frontier_subset_closure)
  have i : Rigid (range (Forms.torusMap v.R v.z)) m.inner := by
    filter_upwards [r,b] with t ht l
    obtain ⟨P,p,k⟩ := l
    exact ⟨P,p,(MotionOn.face_images u a.motion ht).1.trans k⟩
  have k := v.dom.inner.periodicTorus.isCompact_range_torusMap
  refine ⟨w,j,fun ε p => ?_⟩
  filter_upwards [Pose.visible_surface k s a.motion.inner a.launch.1 d j i p,r] with t ht t₀
  rwa [← (MotionOn.face_images u a.motion t₀).1]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
