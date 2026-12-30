/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesScale

/-! # Angular generator of the scaled trial -/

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


namespace Rates
variable (a : Rates)
  {X Y : ℝ → Species.Phase → ℝ} {y T η γ R : ℝ} {Q : ℝ → ℝ}

variable {a}

theorem lap_constant_mul (f : Space → ℝ) (c : ℝ) (p : Space) :
    Bath.AngleTest.lap (fun v => f v * c) p = Bath.AngleTest.lap f p * c := by
  unfold Bath.AngleTest.lap
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let g := Bath.AngleTest.curve f i p
  have e : deriv (Bath.AngleTest.curve (fun v => f v * c) i p) =
      fun t => deriv g t * c :=
    funext fun t => by
      change deriv (fun v => g v * c) t = _
      rw [deriv_mul_const_field]
  rw [e,deriv_mul_const_field]

theorem Pair.flat (h : a.Pair X Y) (s : ℝ) (z : Species.Phase) (i : z.2.1 ∈ a.lost) :
    Bath.AngleTest.lap (fun p => X s (z.1,z.2.1,p)) z.2.2 = 0 := by
  have e := lap_power (fun p => X s (z.1,z.2.1,p)) z.2.2 0 0
    (X s (z.1,z.2.1,z.2.2)) fun u v => by
      rw [pow_zero,mul_one,h.radial _ i s z.1 _ _ v]
  simpa [lower,eigen] using e

theorem Pair.generator_eq (h : a.Pair X Y) {g : Fin 6 → ℝ} (p : 0 < g 1)
    (u : ∀ i ∈ a.lost, 0 < g i) (s : ℝ) :
    (g 1)⁻¹ • generator g (a.shifted X Y g s) =
      generator a.k (X s) + generator 1 (Y s) + scale (a.error g) (generator 1 (X s)) := by
  funext z
  simp only [generator,shifted,scale,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply]
  rw [lap_add' (h.lead.fiber s z.1 z.2.1)
    ((h.aux.fiber s z.1 z.2.1).mul contDiff_const),lap_constant_mul]
  by_cases j : z.2.1 ∈ a.lost
  · have d := u _ j
    rw [h.flat _ z j,factor,ite_eq_left j]
    field_simp
    ring
  have k : Bath.AngleTest.lap (fun p => Y s (z.1,z.2.1,p)) z.2.2 = 0 := by
    simp [h.off _ j,Bath.AngleTest.lap,Bath.AngleTest.curve,Function.comp_def]
  rw [k,error,ite_eq_right j]
  ring

end Rates


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
