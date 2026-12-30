/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphStackCoils

/-! # The inner component is detected through the whole annulus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ShapeAudit

open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PhaseData Stress Metric Persist RotationSeries
open Frequency CoilControl.SmoothBoundary CurvedFace ShapeDerivative TraceProduct
open scoped RealInnerProductSpace ContDiff

variable {i o : CurvedFace} {h k : Label} {K : Set Space} [CompactSpace ↥K]
  {n : ℕ} {μ : ℝ}

/-- Once the outer height vanishes, the outer pressure row alone and
one scalar variation suffice to determine the inner height. -/
theorem interior_detect {T : Map3} {ξ β : ℝ}
    (a : MarkedSeed T (o.X ∘ T) ξ β) (irr : Irrational ξ)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (ran : range o.toTestFace.map = range T)
    (pos : ∀ a u, 0 < i.R a u)
    {f : Space → ℝ} (reg : ∀ q, ContDiffAt ℝ 1 f (i.toTestFace.map q))
    (v : ShapeDerivative i o h k) (ch : ContDiff ℝ 2 h) (ph : SmoothBoundary.Periodic h)
    (cd : ContDiff ℝ 2 v.shell.Y)
    (row : (0 : Label) = shapeRow o k v.shell.Y v.outside.Y) (zero : k = 0)
    (lon : i.pressureResponse h (longitudeField + gradient f) = 0) : h = 0 := by
  subst k
  have ax : circle 0 ∈ core o.R o.z := by
    obtain ⟨δ,pδ,go⟩ := oo
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(go _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  have lab (q : Plane) : ∃ z, o.toTestFace.map z = T q :=
    show T q ∈ range o.toTestFace.map by rw [ran]; exact mem_range_self q
  choose Z hz using lab
  have gone := v.outside.zero_neumann oo ax co v.outerTrace.zero_flux
  obtain ⟨u,d,p,fix,r,fl⟩ := i.shell_test o oo nest v rfl v.second.zero_flux gone hz row
  obtain ⟨U,_,inside,variation⟩ := i.annular_marked o oi oo nest a ran isOpen_univ (subset_univ _)
  obtain ⟨cv,va,vu,pull⟩ := i.longitude_correction pos reg
  have data := i.middle_trace (row := fun _ : ℝ => (0 : Label)) (res := 0)
    a ch ph.first ph.second (variation _ u cd.contDiffOn) inside d p
    (N := o.N ∘ Z) (fun _ => o.unit _)
    (fun q w => o.transport_normal (fun z => (a.ak z trivial).differentiableAt) ran (hz q) w)
    (fun q => by simpa only [Function.comp_apply,hz] using fix (Z q))
    (fun q => by simpa using r q) fl cv va vu pull
  exact data.kill i.irr irr (by funext; simp) rfl lon

end ShapeAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
