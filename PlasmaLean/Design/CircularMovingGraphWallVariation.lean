/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallPhysicalPath
public import PlasmaLean.Design.CircularMovingGraphWallMaterialUniform

/-! # Actual moving interfaces for arbitrary independent tangential displacements -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
variable {B V : Space → Space} {x : Space}

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)

variable {X Y : Space → Space} {f g : Label} {Φ : ℝ → Space ≃ₜ Space}

/-- Both relative increments have continuous extensions across the initial
time on the whole closed core. -/
theorem CorePath.regular (h : CorePath (core v.R v.z) V X Φ) :
    ∃ s : ℝ, 0 < s ∧
      ContinuousOn (Function.uncurry (slipRate (advected v.F Φ)))
        (closedBall 0 s ×ˢ closure (core v.R v.z)) ∧
      ContinuousOn (Function.uncurry (slipRate (concentration Φ)))
        (closedBall 0 s ×ˢ closure (core v.R v.z)) := by
  let L := closure (core v.R v.z)
  have : CompactSpace ↥L := isCompact_iff_compactSpace.mp v.dom.ci
  have live (x) (hx : x ∈ L) := material_joint h.start h.smooth
    (v.coreVac.contDiffOn.contDiffAt (v.coreVac.isOpen.mem_nhds (v.dom.first hx)))
  obtain ⟨a,ca,ea⟩ := material_uniform (K := L) (F := advected v.F Φ)
    (fun x hx => (live x hx).1)
  obtain ⟨b,cb,eb⟩ := material_uniform (K := L) (F := concentration Φ)
    (fun x hx => (live x hx).2)
  obtain ⟨s,ps,good⟩ := nhds_basis_closedBall.mem_iff.mp
    ((ea.and eb).and ((ca.eventually (by simp)).and (cb.eventually (by simp))))
  refine ⟨s,ps,slipRate_cont (a := a) (closedBall_mem_nhds _ ps) ?_
    (ca.differentiableAt one_ne_zero) (fun _ hx => (good hx).1.1),
    slipRate_cont (a := b) (closedBall_mem_nhds _ ps) ?_
    (cb.differentiableAt one_ne_zero) (fun _ hx => (good hx).1.2)⟩
  · exact fun _ hx => (good hx).2.1.continuousAt.continuousWithinAt
  · exact fun _ hx => (good hx).2.2.continuousAt.continuousWithinAt

include u

/-- The interface constraints leave both tangential velocities free. For every
such pair the normalized energy increment converges to the nonnegative form,
for the same physical path at every adiabatic exponent greater than one. -/
theorem physical_variation (pm : 0 < μ) (d : PlasmaMotion i o Ψ f g X Y)
    (cx : ContDiff ℝ 2 X) (cy : ContDiff ℝ 2 Y) :
    ∃ V Φ, PhysicalVariation v H i o W Ψ μ p q f g X Y V Φ := by
  obtain ⟨V,cv,e,w,fi⟩ := extension u d cy
  obtain ⟨Φ,a⟩ := sliding u cv cx (slide_sub d.first fi)
  have rate (x) (hx : x ∈ core v.R v.z) := material_rates_at a.start a.smooth
    (v.coreVac.contDiffOn.contDiffAt (v.coreVac.isOpen.mem_nhds
      (v.dom.first (subset_closure hx))))
    ((inner_side v).div x hx)
    ((cx.sub cv).differentiable (by norm_num) x)
    ((v.dom.oi.eventually_mem hx).mono (fun y hy => a.rate y (subset_closure hy)))
  refine ⟨V,Φ,realizes u pm cv e w fi a (relative_of_rates u a a.regular ?_ ?_)⟩
  · exact fun x hx => (slipRate_zero _ x).trans (rate x hx).1.deriv
  exact fun x hx => (slipRate_zero _ x).trans (rate x hx).2.deriv

end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
