/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchJointProjection

/-! # Time dependent scalar pressure load with exact normalization -/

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


variable {Φ : Space ≃ₜ Space} {h k : Plane → ℝ}

/-- The density here includes the signed material surface weight. -/
def FiniteDensity (_u : WallData v H μ p q b i o U J D W Ψ C)
    (Φ : Space ≃ₜ Space) (h : Plane → ℝ) :=
  ∀ Y : Space → Space, Gap.Static (W \ core v.S v.w) (H+v.correction.Y) Φ Y →
    ∀ Z : Space → Space, ContDiff ℝ 2 Z → EqOn Z 0 Wᶜ →
      chartWork (W \ core v.S v.w) Φ Y Z =
        ∫ y, h y * trace Ψ o (pulledTest Φ Z) y ∂cellMeasure

include u

theorem density_unique (g : Chart W V Φ) (c : ContDiff ℝ 14 Φ)
    (d : FaceRegular o 0 h) (e : FaceRegular o 0 k)
    (a : FiniteDensity u Φ h) (b : FiniteDensity u Φ k) : h = k := by
  obtain ⟨Y,s⟩ := chart_vacuum (outer_side u) g
  apply representation_unique d.1.continuous (periodic_face o d.2)
    e.1.continuous (periodic_face o e.2)
  intro f r l
  obtain ⟨X,x,w,_,p⟩ := frameNormal_test u g c ⟨r,o.descends l.first l.second⟩
  simpa only [p] using (a Y s X x w).symm.trans (b Y s X x w)

theorem finite_initial :
    FiniteDensity u (Homeomorph.refl _) (staticDensity u) := by
  obtain ⟨X,x,k⟩ := static_integral u
  intro Y m Z z w
  rw [work_unique (outer_side u) m x Z]
  have i : pulledTest (Homeomorph.refl _) Z = Z := by
    funext r
    simp [pulledTest,Homeomorph.refl]
  rw [i]
  simpa [chartWork,Homeomorph.refl] using k Z z w

theorem finite_density (a : SmoothClock W R) :
    ∃ h : ℝ → Plane → ℝ, h 0 = staticDensity u ∧
      ∀ᶠ t in 𝓝 (0:ℝ), (∀ z, ContDiffAt ℝ 3 (Function.uncurry h) (t,z)) ∧
        FaceRegular o 3 (h t) ∧ FiniteDensity u (R t) (h t) := by
  obtain ⟨f,s⟩ := (joint_action u a).density u.reg u.wall.op (moved_inside u)
  let h := fun t z => ⟪f t z,normalVector Ψ o (R t) z⟫
  have r : ContDiff ℝ 3 (fun w : ℝ × Plane => normalVector Ψ o (R w.1) w.2) :=
    ((a.frame.of_le (by norm_num)).comp (contDiff_fst.prodMk
      (((u.reg.point_smooth o).of_le (by norm_num)).comp contDiff_snd))).clm_apply
      (((u.reg.normal_smooth o).of_le (by norm_num)).comp contDiff_snd)
  have j : ∀ᶠ t in 𝓝 (0:ℝ), (∀ z, ContDiffAt ℝ 3 (Function.uncurry h) (t,z)) ∧
        FaceRegular o 3 (h t) ∧ FiniteDensity u (R t) (h t) := by
    filter_upwards [s] with t l
    obtain ⟨V,g⟩ := a.chart t
    have c (z) : ContDiffAt ℝ 3 (Function.uncurry h) (t,z) :=
      (l.1 z).inner ℝ r.contDiffAt
    refine ⟨c,⟨?_,?_⟩,fun _ m _ z w => normal_work u g (a.smooth_at t) m z w l.2.2⟩
    · rw [contDiff_iff_contDiffAt]
      exact fun z => (c z).comp z (contDiffAt_const.prodMk contDiffAt_id)
    intro y z e
    simp only [h,l.2.1 _ _ e,vector_single Ψ o (R t) _ _ e]
  refine ⟨h,?_,j⟩
  obtain ⟨_,g⟩ := a.chart 0
  have v := j.self_of_nhds.2
  have c := static_regular u
  apply density_unique u g (a.smooth_at 0)
    ⟨v.1.1.of_le (by simp),v.1.2⟩ ⟨c.1.of_le (by simp),c.2⟩ v.2
  rw [a.initial]
  exact finite_initial u

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
