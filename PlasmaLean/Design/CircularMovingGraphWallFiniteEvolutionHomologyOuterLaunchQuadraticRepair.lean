/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticChart

/-! # A C³ normal correction realizing the exact density -/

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


def repair (Ψ : Space ≃ₜ Space) (o : CurvedFace) (Q : ℝ → Space ≃ₜ Space)
    (d : ℝ → Plane → ℝ) (t : ℝ) (z : Plane) :=
  deficit Ψ o Q d t z • Material.F Q t (movedPoint Ψ o z) (movedNormal Ψ o z)

include u

theorem Ballistic.frame_regular (h : Ballistic u Ω γ R Q P) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, ContDiffAt ℝ 3
      (fun a : ℝ × Plane => Material.F Q a.1 (movedPoint Ψ o a.2)) (t,z) := by
  let A := fun a : ℝ × Plane =>
    ContinuousLinearMap.id ℝ Space + a.1 • grad Q (movedPoint Ψ o a.2)
  have c : ContDiff ℝ 3 A := contDiff_const.add (contDiff_fst.smul (h.spatial.comp contDiff_snd))
  filter_upwards [Eventually.eventually_nhds h.linearShell] with t j z
  apply (c.contDiffAt (x:=(t,z))).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually j] with a ha
  have r : ContDiff ℝ 1 (Material.velocity Q 0) :=
    (smooth_velocity h.collar.regular).comp (contDiff_const.prodMk contDiff_id)
  have y := r.differentiable one_ne_zero (movedPoint Ψ o a.2)
  change fderiv ℝ (Q a.1) (movedPoint Ψ o a.2) = _
  rw [funext ha]
  exact ((hasFDerivAt_id (𝕜:=ℝ) _).add (y.hasFDerivAt.const_smul a.1)).fderiv

theorem Ballistic.admissible_repair (h : Ballistic u Ω γ R Q P) (m : 0 < μ*q)
    (g : 0 < γ) (k : DensityPath u R γ d) :
    ColumnCorrection o (repair Ψ o Q d) := by
  have c : ContDiff ℝ 3 (fun a : ℝ × Plane => movedNormal Ψ o a.2) :=
    ((u.reg.normal_smooth o).of_le (by norm_num)).comp contDiff_snd
  constructor
  · filter_upwards [h.frame_regular u,k.2] with t r j
    constructor
    · intro z
      have f : ContDiffAt ℝ 3 (fun a : ℝ × Plane => Material.J Q a.1 (movedPoint Ψ o a.2))
          (t,z) := ContinuousLinearMap.contDiff_det.contDiffAt.comp _ (r z)
      have l := (f.inv (h.collar.positive t _).ne').mul ((j.1 z).inv (j.2.2.1 z).ne')
      exact (l.sub contDiffAt_const).smul ((r z).clm_apply c.contDiffAt)
    intro y z e
    simp only [repair,deficit,materialDensity,movedPoint,e,movedNormal_descends Ψ o _ _ e,
      j.2.1.2 _ _ e]
  intro z
  have e : ContDiffAt ℝ 2
      (fun t => Material.F Q t (movedPoint Ψ o z) (movedNormal Ψ o z)) 0 :=
    (((h.frame_regular u).self_of_nhds z).clm_apply c.contDiffAt |>.of_le
      (by norm_num : (2:ℕ∞ω) ≤ 3)).comp (f:=fun t => (t,z)) 0
        (contDiffAt_id.prodMk contDiffAt_const)
  exact (h.flat_deficit u m g k z).flat_left (Twice e)

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
