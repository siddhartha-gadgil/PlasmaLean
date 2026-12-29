/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchWallExtend

/-! # Continuity of pulled traction measurements -/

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


variable {Φ : Space ≃ₜ Space}

theorem pulled_continuous (g : Chart W V Φ) {P : Space → ℝ} (c : Continuous P) :
    Continuous (fun a : Space × Space =>
      (fderiv ℝ Φ a.1).det • (fderiv ℝ Φ a.1).inverse (-P (Φ a.1) • a.2)) := by
  have d := g.smooth.continuous_fderiv (by norm_num)
  have j : Continuous (fun x => (fderiv ℝ Φ x).inverse) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact ((invert_chart g x).contDiffAt_map_inverse (n:=1)).continuousAt.comp d.continuousAt
  have f : Continuous (fun x => (fderiv ℝ Φ x).det) := material_det.continuous.comp d
  exact (f.comp continuous_fst).smul ((j.comp continuous_fst).clm_apply
    (((c.comp (Φ.continuous.comp continuous_fst)).neg).smul continuous_snd))

theorem pull_limit (h : RegularMove Ψ) (o : CurvedFace) (g : Chart W V Φ)
    {P : Space → ℝ} (p : Continuous P) (X : ℕ → Space → Space)
    (c : ∀ n, Continuous (X n)) (z : Continuous Z)
    (e : ∀ x, Tendsto (fun p : ℕ × Space => X p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (Z x))) :
    Tendsto (fun n => movedFlux Ψ o (fluxPull Φ ((-P) • X n))) atTop
      (𝓝 (movedFlux Ψ o (fluxPull Φ ((-P) • Z)))) := by
  have a := pulled_continuous g p
  apply flux_limit h o
  · exact fun n => a.comp (continuous_id.prodMk ((c n).comp Φ.continuous))
  · exact a.comp (continuous_id.prodMk (z.comp Φ.continuous))
  intro x
  have l : Tendsto (fun w : ℕ × Space => (w.1,Φ w.2)) (atTop ×ˢ 𝓝 x) (atTop ×ˢ 𝓝 (Φ x)) :=
    tendsto_fst.prodMk ((Φ.continuous.tendsto _).comp tendsto_snd)
  exact (a.tendsto _).comp (tendsto_snd.prodMk_nhds ((e _).comp l))

include u

theorem vacuum_tests (g : Chart W V Φ)
    (y : MemLp Y 2 (volume.restrict (Φ '' (W \ core v.S v.w))))
    {P : Space → ℝ} (s : Continuous P)
    (w : ∀ Z, ContDiff ℝ 2 Z → EqOn Z 0 Wᶜ →
      (∫ x in Φ '' (W \ core v.S v.w), first Z Y 0 x) =
        movedFlux Ψ o (fluxPull Φ ((-P) • Z))) :
    WeakTrace W (Φ '' (W \ core v.S v.w)) Y
      (fun Z => movedFlux Ψ o (fluxPull Φ ((-P) • Z))) := by
  have e : Φ '' (W \ core v.S v.w) ⊆ W :=
    (image_mono sdiff_subset).trans g.keep.subset
  refine ⟨u.wall.op,u.wall.cp,e,Φ.measurableEmbedding.measurableSet_image' (outer_side u).md,
    y,?_,fun X _ => pull_limit u.reg o g s X,w⟩
  let K := Φ '' range (movedPoint Ψ o)
  have k : IsCompact K := by
    unfold K
    rw [u.last]
    exact v.dom.outer.periodicTorus.isCompact_range_torusMap.image Φ.continuous
  have b : K ⊆ Φ '' (W \ core v.S v.w) := by
    apply image_mono
    rw [u.last,Faces.last u,Faces.inner v.dom.oo u.wall.op u.gap]
    exact sdiff_subset
  refine ⟨K,k,fun x hx => ⟨e (b hx),subset_closure (b hx)⟩,fun X Z h => ?_⟩
  apply pull_eq u.reg
  intro x hx
  rw [Pi.smul_apply',Pi.smul_apply',h hx]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
