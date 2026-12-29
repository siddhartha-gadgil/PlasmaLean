/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchMaterialRate

/-! # A polarized necessary compatibility equation at the actual launch -/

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
variable {d : ℝ × Space}


include u

/-- Linearized balance of exterior vacuum work and shell pressure.
The physical velocity X and the labeling velocity Y may differ. The
test Z is independent of both. -/
def Balanced (u : WallData v H μ p q b i o U J D W Ψ C) (X Y : Space → Space) (γ : ℝ) :=
  ∃ c : ContDiff ℝ 1 Y, ∀ Z, ∀ e : ContDiff ℝ 2 Z, EqOn Z 0 Wᶜ →
    vacuumRate (outer_side u) c (e.of_le (by norm_num)) =
      sheet Ψ o (tractionRate v.G X Y (μ*q) γ) Z

theorem gap_visible :
    (side_mem (outer_side u)).toLp _ ∈ (invisibleSpace (W \ core v.S v.w))ᗮ := by
  obtain ⟨Ω,vac,sub,_⟩ := u.pressure.2.2.1
  have inc : closure (W \ core v.S v.w) ⊆ Ω :=
    (closure_mono sdiff_subset).trans (u.wall.inside.trans (interior_subset.trans sub))
  exact corrected_visible (outer_side u).cp (outer_side u).md vac inc v.correction
    (fun _ h => h.2) _

variable (w : Solution v H W μ p q ρ σ γ m I) (hn : IsPreconnected I) (z : 0 ∈ I)
    (n : I.Nontrivial)

include w hn z n

theorem along (c : Regular R) (l : R 0 = Homeomorph.refl _)
    (d : ∀ᶠ t in 𝓝[I] 0, Chart W (displacement R t) (R t) ∧
      Track (core v.S v.w) W (R t) (m.gap t)) :
    Balanced u (Material.velocity m.shell 0) (Material.velocity R 0) γ := by
  refine ⟨vel_reg c,?_⟩
  intro Z b h
  obtain ⟨f,r,k⟩ := vacuum_derivative (W:=W) (outer_side u) c l b (gap_visible u)
  have g := material_derivative u w.motion.shell c w.launch.2.1 l b.continuous γ
  have e : f =ᶠ[𝓝[I] 0] fun t => sheet Ψ o (tractionMap v.G m.shell R (μ*q) γ t) Z := by
    filter_upwards [self_mem_nhdsWithin,d,k.filter_mono nhdsWithin_le_nhds] with t ht a j
    obtain ⟨Y,u₀,m₀⟩ := w.equations t ht
    have q := Track.static u a.2 a.1 (w.motion.chart t ht) u₀
    have b₀ : ContDiff ℝ 1 (Z ∘ (R t).symm) :=
      (b.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)).comp (a.1.backward.of_le (by norm_num))
    have h₀ : EqOn (Z ∘ (R t).symm) 0 Wᶜ := by
      intro x hx
      rw [Function.comp_apply,show (R t).symm x = x from (R t).symm_apply_eq.mpr (a.1.fixed hx).symm]
      exact h hx
    rw [j _ a.1 _ q,a.2.gap,pressure_transport u w.motion ht m₀ b₀ h₀ c
      (fun x _ => Gap.positive a.1 x) a.2.outer,traction_eq]
    rfl
  have a := differentiable_interval hn n 0 z
  have q := (g.hasDerivWithinAt.congr_of_eventuallyEq e (e.eq_of_nhdsWithin z)).derivWithin a
  exact (r.hasDerivWithinAt.derivWithin a).symm.trans q

/-- No extra regularity or motion ansatz is required. Every solution on
a nondegenerate interval through zero must satisfy this equality on its
own material charts, for every smooth wall test. -/
theorem balanced :
    Balanced u (Material.velocity m.shell 0) (Material.velocity m.gap 0) γ := by
  refine along u w hn z n w.motion.gap w.launch.2.2 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  let a := w.motion.chart t ht
  refine ⟨a,track_of_path (Q:=fun _ => m.gap t) v.dom.oo ?_ rfl rfl ?_⟩
  · exact a.smooth.comp contDiff_snd
  exact fun _ _ => ⟨a.fixed,a.keep,rfl⟩

theorem Extension.balanced (a : Extension (core v.S v.w) W m.shell V R) :
    Balanced u (Material.velocity m.shell 0) (Material.velocity R 0) γ := by
  refine along u w hn z n a.regular a.base ?_
  obtain ⟨δ,p,l⟩ := Metric.eventually_nhds_iff.mp (a.face u)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℝ) p)]
    with t ht k
  have i := hn.ordConnected.uIcc_subset z ht
  have j := (convex_ball (0:ℝ) δ).isPreconnected.ordConnected.uIcc_subset (mem_ball_self p) k
  have c : Follows v W m [[0,t]] R := by
    refine ⟨a.regular,a.charts,a.base,?_⟩
    intro s hs
    obtain ⟨_,_,e⟩ := MotionOn.face_images u w.motion (i hs)
    rw [Faces.last u] at e
    rw [← e]
    exact l (j hs)
  exact ⟨a.charts _,c.track w i isPreconnected_uIcc left_mem_uIcc right_mem_uIcc⟩

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
