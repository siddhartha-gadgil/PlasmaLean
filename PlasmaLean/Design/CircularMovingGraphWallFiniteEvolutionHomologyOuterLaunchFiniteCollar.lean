/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFiniteChart
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFiniteDet

/-! # Prescribed transverse jets along an arbitrary smooth interface motion -/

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


def shellCollar (_u : WallData v H μ p q b i o U J D W Ψ C)
    (Ω : Set Space) := Ω ∩ W ∩ (closure (core v.R v.z))ᶜ

variable {Q : ℝ → Space ≃ₜ Space} {B : ℝ → Plane → Space}

include u

theorem prescribed_path (a : SmoothClock W R)
    (z : B 0 = 0) (b : ∀ᶠ t in 𝓝 (0:ℝ),
      (∀ y, ContDiffAt ℝ 3 (Function.uncurry B) (t,y)) ∧ Single o (B t))
    (e : IsOpen Ω) (m : frontier (core v.S v.w) ⊆ Ω) :
    ∃ Q, CollarMotion (shellCollar u Ω) W Q ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ y, Q t (movedPoint Ψ o y) = R t (movedPoint Ψ o y) ∧
        Material.F Q t (movedPoint Ψ o y) = Material.F R t (movedPoint Ψ o y) +
          InnerProductSpace.rankOne ℝ (B t y) (movedNormal Ψ o y) := by
  obtain ⟨X,c,x₀,w⟩ := lift_path u z b
  obtain ⟨s,l,_,_,j⟩ := u.reg.defining o isClosed_empty (empty_disjoint _)
  obtain ⟨D,χ,d,g,k⟩ := local_cut u e m
  let H := fun t => (⇑(R t) - id) + s • X t
  let A := fun t => χ • H t
  have q : ContDiff ℝ 3 (Function.uncurry A) :=
    ((k.smooth.of_le (by norm_num)).comp contDiff_snd).smul
      (((a.reg.of_le (by norm_num)).sub contDiff_snd).add
        (((l.of_le (by norm_num)).comp contDiff_snd).smul c))
  have u₀ : A 0 = 0 := by funext x; simp [A,H,a.initial,x₀]
  have r (t) : tsupport (A t) ⊆ tsupport χ := tsupport_smul_subset_left χ (H t)
  obtain ⟨Q,n,f⟩ := chart_path k.compact (k.shell.trans (fun _ i => i.1.2))
    (show tsupport χ ⊆ shellCollar u Ω from k.shell) q u₀ r
  refine ⟨Q,n,?_⟩
  filter_upwards [w,f] with t h i y
  have v : movedPoint Ψ o y ∈ D := g (by rw [← Faces.last u,← u.last]; exact mem_range_self _)
  have eq : ⇑(Q t) =ᶠ[𝓝 (movedPoint Ψ o y)] ⇑(R t) + s • X t := by
    filter_upwards [d.mem_nhds v] with x hx
    simp only [i,A,H,Pi.smul_apply',k.core (subset_closure hx),Pi.one_apply,one_smul,
      Pi.add_apply,Pi.sub_apply,id_eq]
    abel
  refine ⟨by simpa [(j y).1] using eq.self_of_nhds,?_⟩
  have l' : ContDiff ℝ 3 (X t) := c.comp (contDiff_const.prodMk contDiff_id)
  have p : ContDiff ℝ 3 (s • X t) := (l.of_le (by norm_num)).smul l'
  rw [Material.F,eq.fderiv_eq,fderiv_add ((a.smooth_at t).differentiable (by norm_num) _)
    (p.differentiable (by norm_num) _),
    fderiv_smul (l.differentiable (by norm_num) _) (l'.differentiable (by norm_num) _),
    (j y).1,zero_smul,zero_add,h]
  congr 1
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.smulRight_apply,InnerProductSpace.rankOne_apply,
    ← inner_gradient_left,(j y).2]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
