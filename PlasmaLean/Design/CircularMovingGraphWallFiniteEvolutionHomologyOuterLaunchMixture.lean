/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAngular

/-! # Tangential changes of chart preserve every vacuum period -/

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


variable {Q : ℝ → Space ≃ₜ Space} {e : Plane} {E : Set Space}

def mix (R Q : ℝ → Space ≃ₜ Space) (p : Plane) := (Q p.2).trans (R p.1)

theorem mixed_charts (k : IsCompact (closure W)) (a : SmoothClock W R)
    (b : SmoothClock W Q) : ChartFamily W (mix R Q) := by
  have z : mix R Q 0 = Homeomorph.refl _ := by
    ext1 x
    change R 0 (Q 0 x) = x
    rw [a.initial,b.initial]
    rfl
  have d : ContDiff ℝ 14 (fun s : Plane × Space => mix R Q s.1 s.2) :=
    a.reg.comp (contDiff_fst.fst.prodMk
      (b.reg.comp (contDiff_fst.snd.prodMk contDiff_snd)))
  refine ⟨k,z,d,fun p => ?_⟩
  let L := fun t : ℝ => mix R Q (t • p)
  have l : SmoothClock W L := by
    apply SmoothClock.of_path
    · exact d.comp ((contDiff_fst.smul contDiff_const).prodMk contDiff_snd)
    · simpa [L] using z
    · intro t
      obtain ⟨_,f⟩ := a.chart (t • p).1
      obtain ⟨_,g⟩ := b.chart (t • p).2
      exact g.backward.comp f.backward
    intro t x hx
    obtain ⟨_,f⟩ := a.chart (t • p).1
    obtain ⟨_,g⟩ := b.chart (t • p).2
    change R _ (Q _ x) = _
    rw [g.fixed hx]
    exact f.fixed hx
  simpa [L] using l.chart 1

theorem Angular.track (b : Angular Ψ o E W e Q) (m : IsOpen E)
    (a : SmoothClock W R) (t r : ℝ) : Track E W (mix R Q (t,r)) (R t) := by
  let L := fun s : ℝ => mix R Q (t,(1-s)*r)
  obtain ⟨_,h⟩ := a.chart t
  have c : Regular L := h.smooth.comp
    (b.regular.comp (((contDiff_const.sub contDiff_fst).mul contDiff_const).prodMk contDiff_snd))
  have z : L 0 = mix R Q (t,r) := by simp [L]
  have y : L 1 = R t := by
    ext1 x
    change R t (Q ((1-1)*r) x) = _
    rw [sub_self,zero_mul,b.initial]
    rfl
  apply track_of_path m c z y
  intro s _
  obtain ⟨_,i⟩ := b.chart ((1-s)*r)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    change R t (Q ((1-s)*r) x) = _
    rw [i.fixed hx]
    exact h.fixed hx
  · change (R t ∘ Q ((1-s)*r)) '' W = _
    rw [image_comp,i.keep,h.keep]
  change (R t ∘ Q ((1-s)*r)) '' frontier E = (R t ∘ Q r) '' frontier E
  rw [image_comp,image_comp,(Q _).image_frontier,(Q _).image_frontier,b.stable,b.stable]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
