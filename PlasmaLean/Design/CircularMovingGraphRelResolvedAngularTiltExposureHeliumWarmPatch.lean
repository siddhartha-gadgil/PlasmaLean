/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumCones

/-! # An open active patch for each detector direction -/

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


namespace Exposure

namespace Helium

open Rel.Transfer Rel.Kernel.Local.Reaction

open Velocity LaunchStress
variable {κ : ℝ}

def warm (v : Device τ β) (r : ℝ) : Set Space :=
  {y | 1/2 < fraction r (outsideRegion v) y} ∩ thickening r (frontier (outsideRegion v))

theorem open_warm (v : Device τ β) {r : ℝ} (h : 0 < r) : IsOpen (warm v r) :=
  (isOpen_lt continuous_const
    (smooth_fraction (v.v.dom.co.isBounded.subset subset_closure) h).continuous).inter
      isOpen_thickening

theorem warm_patch (J : Gaps u) (j : 0 < κ) :
    ∃ r₀ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) r₀, ∀ E : Space, Cap u κ E →
    ∃ U : Set Space, IsOpen U ∧ U.Nonempty ∧ U ⊆ warm v r ∧
      ∀ z ∈ U, 1/2 ≤ fraction r (outsideRegion v) z ∧ J.pressure r z ∈ Icc (28:ℝ) 30 ∧
        let V := sheetCurrent r (sheets v) u.weight z
        V ≠ 0 ∧ κ*‖V‖ ≤ |⟪V,E⟫| := by
  obtain ⟨r₀,i,g⟩ := cones u j
  refine ⟨r₀,i,?_⟩
  intro r q E k
  obtain ⟨p,l,⟨z,i,b⟩,h⟩ := g r q E k
  obtain ⟨m,n⟩ := trial_shell (a:=32) (b:=28.8) (f:=J.F) (g:=J.G)
    q.1 v.v.dom.oi.measurableSet b
  change J.pressure r z = 28.8 at n
  have k : Bornology.IsBounded (outsideRegion v) :=
    v.v.dom.co.isBounded.subset subset_closure
  let V := {a | 1/2 < fraction r (outsideRegion v) a} ∩
    J.pressure r ⁻¹' Ioo (28:ℝ) 30
  have o : IsOpen V := (isOpen_lt continuous_const (smooth_fraction k q.1).continuous).inter
    (isOpen_Ioo.preimage (pressure_smooth J q.1).continuous)
  have e : z ∈ V := by
    change 1/2 < fraction r (outsideRegion v) z ∧ J.pressure r z ∈ Ioo (28:ℝ) 30
    rw [m,n]
    norm_num
  refine ⟨V ∩ ball p r,o.inter isOpen_ball,mem_closure_iff.mp i V o e,?_,?_⟩
  · exact fun a y => ⟨y.1.1,mem_thickening_iff.mpr ⟨p,l,y.2⟩⟩
  exact fun a y => ⟨y.1.1.le,Ioo_subset_Icc_self y.1.2,h _ y.2⟩

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
