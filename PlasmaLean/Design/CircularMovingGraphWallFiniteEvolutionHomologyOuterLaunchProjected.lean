/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchMetric

/-! # The full first derivative of the fixed-period vacuum optimizer -/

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

variable {D W : Set Space} {B V X Y Z : Space → Space} {x : Space} {R Q : ℝ → Space ≃ₜ Space}
    {s t μ p q γ : ℝ} {L K : Matrix}
open scoped ShapeCoefficient
variable {d : ℝ × Space}


theorem optimizer_solution {A : Op D} (s : Side D B)
    (h : (side_mem s).toLp B ∈ (invisibleSpace D)ᗮ)
    (g : Acts D (gram R t) A) (i : (Weighted.system (invisibleSpace D) A).IsInvertible)
    (o : Gap.Optimizer D B R t Z) :
    Weighted.solution (invisibleSpace D) A ((side_mem s).toLp B) = (o.mem s).toLp Z := by
  let b := (side_mem s).toLp B
  let z := (o.mem s).toLp Z
  let N := invisibleSpace D
  have j : z - b ∈ N := by
    change (o.mem s).toLp Z - (side_mem s).toLp B ∈ invisibleSpace D
    rw [← MemLp.toLp_sub]
    exact (WallVacuum.mem_iff s.cp _).mpr (Gap.NullFlux.invisible o.null)
  have a : A z ∈ Nᗮ := by
    intro u hu
    have m : NullFlux D u := ⟨Lp.memLp u,(WallVacuum.mem_iff s.cp u).mp hu⟩
    have l := g.toLp_pair (o.mem s) m.mem
    rw [Lp.toLp_coeFn] at l
    rw [real_inner_comm]
    exact l.trans ((setIntegral_congr_fun s.md (fun x _ => gram_eq R t x (Z x) (u x))).trans
      (o.stationary _ m))
  have e : Weighted.system N A z = b := by
    change z + N.starProjection (A z - z) = b
    have y := N.starProjection_eq_self_iff.mpr j
    rw [map_sub,N.starProjection_apply_eq_zero_iff.mpr h,sub_zero] at y
    rw [map_sub,N.starProjection_apply_eq_zero_iff.mpr a,y]
    abel
  change (Weighted.system N A).inverse b = z
  rw [← e]
  exact i.inverse_apply_self z

def hidden (s : Side D B) (c : ContDiff ℝ 1 V) : ShellL2 D :=
  (invisibleSpace D).starProjection ((frozen_mem s c).toLp _)

theorem vel_reg (r : Regular R) : ContDiff ℝ 1 (Material.velocity R 0) :=
  (smooth_velocity r).comp (contDiff_const.prodMk contDiff_id)

/-- Flux conservation and the vacuum variational equation identify
a differentiable representative in one fixed Hilbert space. The
representative agrees with every optimizer for that material chart,
without requiring a chosen time-dependent vacuum field. -/
theorem projected (s : Side D B) (h : (side_mem s).toLp B ∈ (invisibleSpace D)ᗮ)
    (c : Regular R) (z : R 0 = Homeomorph.refl _) :
    ∃ u : ℝ → ShellL2 D, u 0 = (side_mem s).toLp B ∧
      HasDerivAt u (-(hidden s (vel_reg c))) 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ Z, ∀ o : Gap.Optimizer D B R t Z, u t = (o.mem s).toLp Z := by
  obtain ⟨A,H,g,e,b,j⟩ := gram_ops c z s.cp s.md
  let N := invisibleSpace D
  let u := fun t => Weighted.solution N (A t) ((side_mem s).toLp B)
  refine ⟨u,by dsimp only [u]; rw [e,Weighted.at_id],?_,?_⟩
  · obtain ⟨Ω,o,k,l⟩ := s.ext
    have a := eulerian_rate s.cp s.md o k l (vel_reg c) s.curl s.div (side_mem s)
      (frozen_mem s (vel_reg c)) g e (by
        filter_upwards [j ((side_mem s).toLp B),(side_mem s).coeFn_toLp] with x hx he
        rw [hx,he]
        rfl)
    let w := (frozen_mem s (vel_reg c)).toLp _
    have r := a.sub ((hasDerivAt_id' (0:ℝ)).smul_const w)
    have f : (fun t => u t + t • w) - (fun t : ℝ => t • w) = u := by
      funext t
      simp
    rw [f,one_smul] at r
    change HasDerivAt u (w - N.starProjection w - w) 0 at r
    rwa [sub_right_comm,sub_self,zero_sub] at r
  have l : Tendsto A (𝓝 0) (𝓝 (ContinuousLinearMap.id ℝ _)) := e ▸ g.continuousAt.tendsto
  filter_upwards [b,l.eventually (Weighted.near N)] with t hb hl Z o
  exact optimizer_solution s h hb hl.1 o

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
