/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureProfile

/-! # Superposition for the inhomogeneous angular equation -/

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


open Bath.AngleTest
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
open Rel.Mild.Pulse.Retarded.Tilt
variable {X Y : ℝ → Species.Phase → ℝ}

theorem lap_add' {f g : Space → ℝ} (h : ContDiff ℝ 2 f) (k : ContDiff ℝ 2 g)
    (p : Space) :
    Bath.AngleTest.lap (fun u => f u + g u) p =
      Bath.AngleTest.lap f p + Bath.AngleTest.lap g p := by
  unfold Bath.AngleTest.lap
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have u := Bath.AngleTest.smooth h i p
  have v := Bath.AngleTest.smooth k i p
  have d : deriv (curve (fun x => f x + g x) i p) =
      fun t => deriv (curve f i p) t + deriv (curve g i p) t :=
    funext fun t => deriv_add (u.differentiable (by norm_num) t)
      (v.differentiable (by norm_num) t)
  rw [d]
  exact deriv_add (Lap.differentiable_deriv u.contDiffAt)
    (Lap.differentiable_deriv v.contDiffAt)

theorem forced_add (h : Profile X) (k : Profile Y) :
    forced (X + Y) = forced X + forced Y := by
  funext s z
  simp only [forced,Pi.add_apply,Exposure.lap]
  rw [deriv_fun_add ((h.time z).differentiable (by simp) s)
    ((k.time z).differentiable (by simp) s),
    lap_add' (h.fiber s z.1 z.2.1) (k.fiber s z.1 z.2.1)]
  ring

theorem Reachable.add (h : Reachable X) (k : Reachable Y) : Reachable (X + Y) := by
  obtain ⟨x,F,a,m⟩ := h
  obtain ⟨y,G,b,n⟩ := k
  exact ⟨x.add y,F + G,a.add b,(forced_add a.toProfile b.toProfile).trans
    (congrArg₂ (· + ·) m n)⟩

theorem Reachable.sum {ι : Type*} (D : Finset ι) {f : ι → ℝ → Species.Phase → ℝ}
    (h : ∀ i ∈ D, Reachable (f i)) : Reachable (∑ i ∈ D, f i) := by
  induction D using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact reachable_zero
  | @insert i D e ih =>
    rw [Finset.sum_insert e]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun x y => h x
      (Finset.mem_insert_of_mem y)))


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
