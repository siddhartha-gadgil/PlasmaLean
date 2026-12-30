/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumReciprocal

/-! # No universal quartic interval at the two active rates alone -/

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


namespace Tritium
open _root_.PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

variable {β' : Fin 6 → ℝ} {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
  {r : Measurement dc} {r' : Measurement dd} {U : Set Space} {H : Species.Phase → ℝ}

variable {G G' : Space → Space → ℝ} {C R : ℝ}

variable {σ : ℝ}

variable {θ : ℝ → Fin 6 → ℝ}
    {device : ∀ t : ℝ, BalancedPulse b W S w Λ L F hi (fun i z => θ t i/z^3)}

open Sensor
variable {E : Space}

variable {η : ℝ} {m : ℝ → ℝ}

theorem Reciprocal.fails (j : Reciprocal d D E α δ η) {T : ℝ} (p : 0 < T) :
    ∀ᶠ y : ℝ in atTop,
    ∀ d' : BalancedPulse b W S w Λ L F hi (fun i z => rates α y i/z^3), ∀ r : Measurement d',
      ¬ Fits (Sensor.measuredJoules d' D E r) (Sensor.price D E (affine d (α 0) 0)) η T := by
  obtain ⟨_,_,K,_,_,_,h⟩ := j
  filter_upwards [h,eventually_ge_atTop (K/T),eventually_gt_atTop 0] with y a w py
  intro d' r f
  have i := (a.2 d' r).2.2.2.2 T f
  apply i.not_ge
  rw [div_le_iff₀ py,mul_comm]
  exact (div_le_iff₀ p).mp w

def pureD (R : ℝ) (i : Fin 6) := if i = 0 then R else 0

theorem pure_pos {R : ℝ} (p : 0 < R) : ∀ i, 0 ≤ pureD R i := by
  intro i
  unfold pureD
  split
  · exact p.le
  exact le_rfl

/-- A single measurement window, polarization and relative tolerance.
Only the tritium rate y changes. The counterexample excludes every
positive duration, even when the evolution can be selected separately
at each rate. -/
def Obstruction (d₀ : BalancedPulse b W S w Λ L F hi rate) (E : Space) :=
  ∃ R > (0:ℝ), ∃ δ > (0:ℝ), ∃ η ∈ Ioo (0:ℝ) 1,
  ∃ D : Set Space, MeasurableSet D ∧ rim v w Λ δ ⊆ D ∧ D ⊆ expand Λ v.W ∧
    Reciprocal d₀ D E (pureD R) δ η ∧
    ∀ T > (0:ℝ), ∀ᶠ y : ℝ in atTop,
      ∀ d' : BalancedPulse b W S w Λ L F hi (fun i z => rates (pureD R) y i/z^3),
        ∀ r : Measurement d',
        ¬ Fits (Sensor.measuredJoules d' D E r) (Sensor.price D E (affine d₀ R 0)) η T

theorem SharpInterval.obstruction (h : SharpInterval d E) : Obstruction d E := by
  obtain ⟨U,_,_,_,f⟩ := h 1 zero_lt_one
  obtain ⟨R,k,j⟩ := f.exists
  obtain ⟨δ,p,o,n,q,l⟩ := j.exists
  obtain ⟨η,w₁,g⟩ := l.exists
  have a := g (pureD R) (pure_pos k) rfl rfl
  exact ⟨R,k,δ,p,η,w₁,U ∪ rim v w Λ δ,o,n,q,a,fun _ u => a.fails u⟩

def UniformDipoleTime (d₀ : BalancedPulse b W S w Λ L F hi rate) :=
  ∀ δ > (0:ℝ), ∀ η ∈ Ioo (0:ℝ) 1, ∃ A > (0:ℝ), ∀ α : Fin 6 → ℝ,
    (∀ i, 0 ≤ α i) →
    ∃ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), ∃ r : Measurement d,
      CommonFit d₀ r δ η (A/(1+α 0+α 2))

theorem Obstruction.failure (j : Obstruction d E) (u : ‖E‖ = 1) :
    ¬ UniformDipoleTime d := by
  obtain ⟨R,v,δ,p,η,w,D,o,n,q,_,f⟩ := j
  intro h
  obtain ⟨A,j,k⟩ := h δ p η w
  have a := f (A/(1+R+0)) (by positivity)
  obtain ⟨y,b,m⟩ := (a.and (eventually_ge_atTop 0)).exists
  obtain ⟨d',r,i⟩ := k (rates (pureD R) y) (rates_pos (pure_pos v) m)
  exact b d' r (i.2 D o n q E u)

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
