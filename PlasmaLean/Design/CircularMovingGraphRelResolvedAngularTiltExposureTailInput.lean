/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailOrbit
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRead

/-! # Phase representatives for collision estimates at finite exposure -/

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

variable (d : BalancedPulse b W S w Λ L F hi rate)

variable {f g : Species.Phase → ℝ}

theorem datum_ae (h : MemLp f 1 Species.ν) :
    ⇑(data f) =ᵐ[Species.ν] f := by
  rw [data,dite_eq_left h]
  exact h.coeFn_toLp

theorem size_pack (h : MemLp f 2 Species.ν) : ‖pack f‖ = Angular.size f := by
  rw [Lp.norm_def,eLpNorm_congr_ae (pack_ae h)]
  rfl

theorem pack_sub (h : MemLp f 2 Species.ν) (j : MemLp g 2 Species.ν) :
    pack f-pack g = pack (f-g) := by
  apply Lp.ext
  exact (Lp.coeFn_sub ..).trans (((pack_ae h).sub (pack_ae j)).trans
    (pack_ae (h.sub j)).symm)

structure Input (L : ℝ) (f : Species.Phase → ℝ) : Prop where
  test : TestProfile f
  cap : ∀ z, f z ≠ 0 → ‖z.2.2‖ ≤ L

theorem Input.ae (h : Input L f) : ⇑(data f) =ᵐ[Species.ν] f :=
  datum_ae (h.test.continuous.memLp_of_hasCompactSupport h.test.compact)

theorem Input.mem (h : Input L f) : MemLp (⇑(data f)) 2 Species.ν :=
  h.test.mem.ae_eq h.ae.symm

theorem Input.truncated (h : Input L f) : Truncated L (data f) := by
  filter_upwards [h.ae] with z e a
  rw [e]
  exact Classical.byContradiction fun k => a (mem_closedBall_zero_iff.mpr (h.cap z k))

theorem orbit_input (h : 0 ≤ s) : Input L (orbit d s) := by
  refine ⟨orbit_test d h,?_⟩
  obtain ⟨A,_,a⟩ := angular_cylinder d.profile.data
  intro z m
  have p : z ∈ Angular.cylinder A b.Rₘ := by
    by_contra n
    exact m (a _ _ z n).1
  exact (mem_closedBall_zero_iff.mp p.2.2).trans (margin d)

theorem resting_input : Input L (resting d) := by
  refine ⟨resting_test d,?_⟩
  obtain ⟨A,_,h⟩ := piece_ball d.profile.data
  rintro ⟨z,i,p⟩ m
  by_cases l : i = 1
  · subst i
    exact (h .scalar 1 z p m).2.trans (margin d)
  simp only [resting,ite_eq_right l,← orbit_zero d] at m
  exact (orbit_input d le_rfl).cap _ m

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
