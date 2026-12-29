/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterComparisonRate

/-! # The shape energy changes only by transverse pressure work -/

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

namespace Affine

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


variable (a : Comparison (core v.S v.w) W R φ f N)
    (w : Solution v H W μ p q ρ σ γ m I)
    {I' : Set ℝ} (sub : I' ⊆ I) (hn : IsPreconnected I') (z : 0 ∈ I')
    (h : ∀ t ∈ I', EqOn (m.shell t) (move (f t)) (range (Forms.torusMap v.S v.w)))

include u a h

theorem labels (ht : t ∈ I') : EqOn (m.shell t) (R t) (range (Forms.torusMap v.S v.w)) :=
  fun _ hx => (h _ ht hx).trans (a.applied t
    (frontier_subset_closure ((Faces.last u).subset hx))).symm

include w sub hn z

theorem tracking (ht : t ∈ I') : Track (core v.S v.w) W (R t) (m.gap t) := by
  apply history (B:=displacement m.gap) v.dom.oo a.regular w.motion.gap
    (w.launch.2.2.trans a.base.symm) a.charts
  intro s hs
  have j := segment_mem hn z ht hs
  refine ⟨w.motion.chart _ (sub j),?_⟩
  rw [← shell_image v.dom.oi v.dom.oo v.nested (w.motion.shellImage _ (sub j)),
    ← Faces.last u]
  exact (labels u a h j).image_eq

theorem measurement (ht : t ∈ I') :
    HasDerivAt (potential v H W μ p q γ R f)
      (2 * transfer Ψ o v.G m.shell t (1+(f t).1) (μ*q) γ (Material.velocity R t)) t := by
  have j := tracking u a w sub hn z h ht
  obtain ⟨Y,b,g⟩ := w.equations t (sub ht)
  have k := Track.static u j (a.charts _) (w.motion.chart _ (sub ht)) b
  have e : EqOn (Material.velocity R t) (spatialVelocity R t ∘ m.shell t)
      (range (Forms.torusMap v.S v.w)) := by
    intro x hx
    rw [Function.comp_apply,labels u a h ht hx,spatialVelocity,Function.comp_apply,
      Homeomorph.symm_apply_apply]
  have i := boundary_power u w.motion (sub ht) g (h _ ht)
    (a.material t) (a.spatial t) (a.spatial_wall t) e
  have y := Comparison.derivative u a k w.adiabatic
  rw [effort,j.gap,i,← transfer_eq u w.motion (sub ht) (a.material t) (a.scale t)] at y
  exact y

omit sub z in
theorem same_velocity (n : I'.Nontrivial) (ht : t ∈ I') :
    EqOn (Material.velocity m.shell t) (Material.velocity R t)
      (range (Forms.torusMap v.S v.w)) := by
  intro x hx
  have d := differentiable_interval hn n t ht
  have i := (rate_R a.regular t x).hasDerivWithinAt (s:=I') |>.congr
    (fun _ hs => labels u a h hs hx) (labels u a h ht hx)
  exact ((rate_R w.motion.shell t x).hasDerivWithinAt.derivWithin d).symm.trans (i.derivWithin d)

/-- The derivative uses only quantities on the actual interface. The
extension of the comparison charts to the interior and the gap drops out. -/
theorem rate (n : I'.Nontrivial) (ht : t ∈ I') :
    HasDerivAt (potential v H W μ p q γ R f)
      (2 * transfer Ψ o v.G m.shell t (1+(f t).1) (μ*q) γ
        (Material.velocity m.shell t)) t := by
  have b : areaRate Ψ o (Material.velocity m.shell t) = areaRate Ψ o (Material.velocity R t) := by
    ext1 y
    rw [areaRate,areaRate,u.last,same_velocity u a w hn h n ht (mem_range_self y)]
  rw [transfer,b]
  exact measurement u a w sub hn z h ht

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
