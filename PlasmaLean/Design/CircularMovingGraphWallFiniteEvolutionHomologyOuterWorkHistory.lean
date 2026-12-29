/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterPressureFlux

/-! # Vacuum energy derivative for completely arbitrary surface shapes and labels -/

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

namespace Slip

open Outer.Affine

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


/-- Test motions of the physical boundary can be represented by any regular
wall chart with the same surface history starting from the original labels. -/
structure Follows (v : TraceVacuum l j A M G F) (W : Set Space) (m : Paths) (I : Set ℝ)
    (R : ℝ → Space ≃ₜ Space) : Prop where
  regular : Regular R
  charts : ∀ t, Chart W (displacement R t) (R t)
  base : R 0 = Homeomorph.refl _
  face : ∀ t ∈ I, m.gap t '' frontier (core v.S v.w) = R t '' frontier (core v.S v.w)

variable {I' : Set ℝ} (a : Follows v W m I' R)

theorem Follows.smooth (a : Follows v W m I' R) (t : ℝ) :
    ContDiff ℝ 1 (spatialVelocity R t) := by
  have c : ContDiff ℝ 1 (Material.velocity R t) :=
    (smooth_velocity a.regular).comp (contDiff_const.prodMk contDiff_id)
  exact c.comp ((a.charts _).backward.of_le (by norm_num))

theorem Follows.fixed (a : Follows v W m I' R) (t : ℝ) :
    EqOn (spatialVelocity R t) 0 Wᶜ := by
  intro x hx
  have j : (R t).symm x = x := (R t).symm_apply_eq.mpr ((a.charts t).fixed hx).symm
  have e : (fun t => R t x) = fun _ => x := funext fun s => (a.charts s).fixed hx
  rw [spatialVelocity,Function.comp_apply,j,Material.velocity,e,deriv_const]
  rfl

variable (w : Solution v H W μ p q ρ σ γ m I)
    (sub : I' ⊆ I) (hn : IsPreconnected I') (z : 0 ∈ I')
include a w sub hn z

theorem Follows.track (ht : t ∈ I') : Track (core v.S v.w) W (R t) (m.gap t) := by
  apply history (B:=displacement m.gap) v.dom.oo a.regular w.motion.gap
    (w.launch.2.2.trans a.base.symm) a.charts
  intro s hs
  have j := segment_mem hn z ht hs
  exact ⟨w.motion.chart _ (sub j),a.face _ j⟩

include u

theorem Follows.work (ht : t ∈ I') :
    ∃ Y, Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (R t) Y ∧
      effort (W \ core v.S v.w) R t Y =
        movedFlux Ψ o (fluxPull (R t) ((-pressure v.G m.shell (μ*q) γ t) •
          spatialVelocity R t)) := by
  have j := a.track w sub hn z ht
  obtain ⟨Y,b,g⟩ := w.equations _ (sub ht)
  refine ⟨Y,Track.static u j (a.charts t) (w.motion.chart t (sub ht)) b,?_⟩
  rw [effort,j.gap]
  exact pressure_transport u w.motion (sub ht) g (a.smooth t) (a.fixed t) a.regular
    (fun x _ => Gap.positive (a.charts t) x) j.outer

theorem Follows.energy_rate (ht : t ∈ I') :
    HasDerivAt (fun t => Gap.minimum (W \ core v.S v.w) (H+v.correction.Y) (R t))
      (2 * movedFlux Ψ o (fluxPull (R t) ((-pressure v.G m.shell (μ*q) γ t) •
        spatialVelocity R t))) t := by
  obtain ⟨Y,b,g⟩ := a.work u w sub hn z ht
  rw [← g]
  exact (b.rate_spatial (outer_side u) (fun t _ => a.charts t)
    a.regular (mem_univ t)).hasDerivAt univ_mem

end Slip

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
