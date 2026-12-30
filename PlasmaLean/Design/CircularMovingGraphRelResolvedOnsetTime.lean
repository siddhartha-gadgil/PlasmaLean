/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetLocalTime

/-! # Linear-in-time control independent of the angular regularization -/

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

variable (d : BalancedPulse b W S w Λ L F hi rate)
open Average

def firstState (n : ℕ) (t : ℝ) :=
  (d.evolution.run n).u (projIcc 0 10 (by norm_num) t)

def sourceCap (_d : BalancedPulse b W S w Λ L F hi rate) :=
  CapLocal.ceiling (charges (chargeUnit ε)) (b.P.A+10*b.N) L

def launchRate (R : ℝ) :=
  Real.sqrt (volume.real (ball (0:Space) (R+1))) * sourceCap d + ‖current₀ d‖

theorem field_time (R : ℝ) (n : ℕ) (p : 1 ≤ (d.evolution.run n).time)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ‖localization 0 R (firstState d n t - field v d.width d.length)‖ ≤ t * launchRate d R := by
  let m := d.evolution.run n
  let k := d.evolution.k n
  let z := m.pulse.evolution
  let j := Mild.emission masses (charges (chargeUnit ε)) masses_pos m.time z.equation.cont
  let G := MaxwellGroup.extend m.pos.le (k.drive j)
  have pk : 0 ≤ sourceCap d := CapLocal.ceiling_pos _ b.box _
  have h (z₀ : ℝ) : ∀ᵐ a, ‖G z₀ a‖ ≤ sourceCap d := by
    let s := projIcc 0 m.time m.pos.le z₀
    have q := (z.box s.val s.property).mono
      (add_le_add_right (mul_le_mul_of_nonneg_right (s.property.2.trans m.le)
        m.source.safe.growth) b.P.A)
    have j := CapLocal.bounded_moments masses (charges (chargeUnit ε)) masses_pos q
      (m.support _ s.property)
    let c := Species.current masses (charges (chargeUnit ε)) masses_pos (m.f s.val)
    change ∀ᵐ a, ‖(-k.source c) a‖ ≤ sourceCap d
    filter_upwards [Lp.coeFn_neg (k.source c), CapLocal.source_cap k
      (LaunchCap.mass (d.evolution.unit n)) pk (j.mono fun _ x => x.2)] with a i l
    rw [i,Pi.neg_apply,norm_neg]
    exact l
  have a : firstState d n t = forced (field v d.width d.length) G t := by
    have s : t ∈ Icc 0 m.time := Icc_subset_Icc_right p ht
    rw [firstState,projIcc_of_mem _ (Icc_subset_Icc_right m.le s)]
    exact z.field.equation ⟨t,s⟩
  rw [a]
  exact local_time R ht (fixed d ht.1) (extend_cont _ _) h pk

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
