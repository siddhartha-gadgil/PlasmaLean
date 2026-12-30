/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceFrame
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticPrimitive

/-! # One-sided vacuum primitives and the two physical longitudinal periods -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Sensor
open Real Forms Contract

theorem chart_mem (v : Device τ β) (q : Plane) :
    chart v q ∈ closure (outsideRegion v) \ outsideRegion v := by
  obtain ⟨d,l⟩ := outer_level v
  rw [← face_chart,← v.v.dom.oo.frontier_eq,l.front]
  exact mem_range_self q

theorem lift_outer (v : Device τ β) : ∃ U,
    Lifted v (exterior v) U 0 (toroidalPeriod v.H v.v.S v.v.w 0) := by
  obtain ⟨Ω,h,s,_⟩ := v.wall.pressure.2.2.1
  obtain ⟨U,a,b,c⟩ := Conduction.corrected_primitive v.v.dom.outer h
    (fun q => s (v.v.dom.outside (mem_range_self q)).2)
    v.v.correction.cu (fun q => v.v.correction.grad _ (chart_mem v q).2) v.outer
  refine ⟨U,fun x y => ?_,fun x y => ?_,fun q => (c q).differentiableAt,?_⟩
  · simpa using a (x,y)
  · simpa using b (x,y)
  intro q z
  rw [(c q).fderiv]
  rfl

theorem curl_trace (v : Device τ β) (q : Plane) : fieldCurl v.v.G (chart v q) = 0 := by
  have k : chart v q ∈ v.v.V := (v.v.dom.outside (mem_range_self q)).1
  obtain ⟨a,n⟩ := chart_mem v q
  have d := (v.v.shellVac.contDiffOn.contDiffAt
    (v.v.shellVac.isOpen.mem_nhds k)).continuousAt_fderiv one_ne_zero
  have c : ContinuousAt (fieldCurl v.v.G) (chart v q) := by
    unfold fieldCurl curlOp
    fun_prop
  by_contra g
  have r : ∀ᶠ z in 𝓝 (chart v q), z ∉ closure (Mollifier.inside v) :=
    isClosed_closure.isOpen_compl.mem_nhds (fun h => n (v.v.nested h))
  obtain ⟨z,t,i,j⟩ := ((mem_closure_iff_frequently.mp a).and_eventually
    (r.and (c.eventually_ne g))).exists
  exact j (v.v.shellVac.curl_eq_zero z ⟨t,i⟩)

theorem lift_shell (v : Device τ β) : ∃ U,
    Lifted v v.v.G U (poloidalPeriod v.v.G v.v.S v.v.w 0)
      (toroidalPeriod v.v.G v.v.S v.v.w 0) := by
  let X := Forms.torusMap v.v.S v.v.w
  let T := v.v.dom.outer.toPeriodicC2Torus
  have o := v.v.shellVac.isOpen
  have c := v.v.shellVac.contDiffOn
  have m (q : Plane) : X q ∈ v.v.V := (v.v.dom.outside (mem_range_self q)).1
  have cb (q : Plane) : ContinuousAt v.v.G (X q) :=
    (c.contDiffAt (o.mem_nhds (m q))).continuousAt
  have symm (q x y : Plane) :
      fderiv ℝ (torusForm v.v.G v.v.S v.v.w) q x y =
      fderiv ℝ (torusForm v.v.G v.v.S v.v.w) q y x := by
    have h : IsSymmSndFDerivAt ℝ X q := T.contDiff_torusMap.contDiffAt.isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField])
    rw [T.fderiv_torusForm_apply o c m,T.fderiv_torusForm_apply o c m,h.eq x y]
    exact congrArg (fun t => ⟪v.v.G (X q),fderiv ℝ (fderiv ℝ X) q y x⟫ + t)
      (inner_apply_symm_of_curlOp_eq_zero (curl_trace v q)
        (fderiv ℝ X q x) (fderiv ℝ X q y))
  obtain ⟨U,hU⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ
    (T.differentiable_torusForm o c m).differentiableOn (fun q _ => symm q)
  have d (q) := hU q (mem_univ q)
  refine ⟨U,fun x y => T.torusPotential_add_θ cb d x y 0,
    fun x y => T.torusPotential_add_φ cb d x y 0,fun q => (d q).differentiableAt,?_⟩
  intro q z
  rw [(d q).fderiv]
  rfl

/-- Everything except the angle marking, the existing physical flux
frame and the inequality of two actual toroidal circulations follows
from the device axioms, including at the one-sided vacuum trace. -/
theorem period_span {Θ : ℝ → ℝ → ℝ}
    (p : PoloidalAngle v.v.S v.v.w (fun _ => 1) (fun _ => 0) Θ)
    (h : FluxFrame (chart v) (v.v.G ∘ chart v) (exterior v ∘ chart v))
    (k : toroidalPeriod v.H v.v.S v.v.w 0 ≠ toroidalPeriod v.v.G v.v.S v.v.w 0) :
    SharpSpan v := by
  obtain ⟨_,a⟩ := lift_outer v
  obtain ⟨_,b⟩ := lift_shell v
  exact frame_span p a b k h

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
