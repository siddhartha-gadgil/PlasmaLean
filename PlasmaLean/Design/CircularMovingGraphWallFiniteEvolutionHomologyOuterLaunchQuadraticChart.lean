/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticExtension

/-! # Applying a transverse correction to a whole material chart -/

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

namespace Quadratic

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ} {T : ℝ → Plane → Space}

variable {z : Plane} {a : ℝ × Space}
variable {P : ℝ → Plane → ℝ}
variable {B : ℝ → Plane → Space} {S : ℝ → Space ≃ₜ Space} {Y₀ : ℝ → Space → Space}


structure Correction (Ψ : Space ≃ₜ Space) (o : CurvedFace)
    (Q S : ℝ → Space ≃ₜ Space) (B : ℝ → Plane → Space) : Prop where
  launch : Material.velocity S 0 = Material.velocity Q 0
  force : Material.acceleration S 0 = Material.acceleration Q 0
  frame : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, S t (movedPoint Ψ o z) = Q t (movedPoint Ψ o z) ∧
    Material.F S t (movedPoint Ψ o z) =
      adjust (Material.F Q t (movedPoint Ψ o z)) (movedNormal Ψ o z) (B t z)

theorem Extension.correct (h : Extension Ψ o Ω B Y₀)
    (a : CollarMotion Ω W Q) (b : Ω ⊆ W) :
    ∃ S, CollarMotion Ω W S ∧ Correction Ψ o Q S B := by
  obtain ⟨K,k,i,l⟩ := h.support
  obtain ⟨J,r,y,m⟩ := a.support
  let A : ℝ → Space → Space := fun t => displacement Q t + Y₀ t
  have g : ContDiff ℝ 3 (Function.uncurry A) :=
    (a.reg.sub contDiff_snd).add h.regular
  have z : A 0 = 0 := by
    funext x
    simp [A,displacement,a.initial,(h.flat x).value]
  have v (t) : tsupport (A t) ⊆ J ∪ K :=
    (tsupport_add _ _).trans (union_subset_union (m t) (l t))
  have u : J ∪ K ⊆ Ω := union_subset y i
  obtain ⟨S,c,d⟩ := chart_path (r.union k) (u.trans b) u g z v
  have f : ∀ᶠ t in 𝓝 (0:ℝ), ⇑(S t) = ⇑(Q t) + Y₀ t := by
    filter_upwards [d] with t e
    ext1 x
    rw [e]
    simp only [A,displacement,Pi.add_apply]
    abel
  have q (x) : Two (fun t => S t x) (Q 0 x) (Material.velocity Q 0 x)
      (Material.acceleration Q 0 x) := by
    have n : ContDiff ℝ 2 (fun t => Q t x) := a.regular.comp (contDiff_id.prodMk contDiff_const)
    exact ((Twice n.contDiffAt).flat_add (h.flat x)).congr
      (f.mono fun _ e => congrFun e x)
  refine ⟨S,c,funext fun x => (q x).slope,funext fun x => (q x).twice.deriv,?_⟩
  filter_upwards [f,h.sheet] with t e i z
  have j : ContDiff ℝ 3 (Y₀ t) := h.regular.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨by rw [e,Pi.add_apply,(i z).1,add_zero],?_⟩
  rw [Material.F,e,fderiv_add ((a.chart t).smooth.differentiable (by norm_num) _)
    (j.differentiable (by norm_num) _),(i z).2]
  rfl

include u in
theorem ColumnCorrection.correct (h : ColumnCorrection o B)
    (a : IsOpen Ω) (b : frontier (core v.S v.w) ⊆ Ω)
    (c : CollarMotion (shellCollar u Ω) W Q) :
    ∃ S, CollarMotion (shellCollar u Ω) W S ∧ Correction Ψ o Q S B := by
  obtain ⟨_,k⟩ := h.extend u a b
  exact k.correct c (fun _ x => x.1.2)

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
