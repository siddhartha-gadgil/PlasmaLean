/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPower

/-! # Strict gain with measured SI startup and recorded fusion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Cuts PhaseData Contract Rel.Transfer PhotonCost
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {r' : CompleteRun v H x y (Spatial.chargeUnit ε) 10 pt P P₀ R N Q L s rate Λ tol}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}

theorem recorded_release (pl : 0 < Λ) (j : Operation.Cells P M L u)
    (h : Observed q.tested.cuts (σ.signals (Operation.powers a.p P u)) σ.meter q.k
      (SI.light*Λ) tol electric l')
    (t : ℝ) (ht : t ∈ Retain.I) :
    (Distributed.jouleUnit*Λ^3)*(17589*released v Λ a.p P u t) ≤ l'.fusion.total t := by
  let ρ := occupied (scaledOuter v (SI.light*Λ)) q.E
  have n := q.tested.cuts
  have pr : ρ ∈ Ioc (0:ℝ) 1 := ⟨n.geometry.inner.trans n.occupied_mem.1,n.occupied_mem.2⟩
  have sub : (l'.volume ρ).fusion.total t ≤ l'.fusion.total t :=
    (l'.volume ρ).fusion.total_mono l'.fusion (fun _ s => (h.ledger.fusion.bound pr s).2) ht
  refine le_trans (le_of_eq ?_) sub
  have k : (l'.volume ρ).fusion.total t = (Distributed.jouleUnit*17589) *
      burn a.p P u (scaledOuter v Λ) t := by
    rw [PulseRate.total,burn,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro w hw
    have pw := uIcc_subset_Icc (show (0:ℝ) ∈ Icc (0:ℝ) 10 by norm_num) ht hw
    rw [h.recorded.fusion ρ pr w pw,show q.Z ρ = scaledOuter v (SI.light*Λ) from n.second]
    exact physical_release a.p w
  rw [k,burn_union pl j _ _ ht]
  ring

/-- One physical record, including its prescribed profiles and startup.
The strict gain is independent of the validity of the small-cut floors. -/
structure GainRecord (q : Survey v W B d D Λ) (σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W))
    (b : Calibrated) (P : Parameters) (u : ℝ → Space → Cell)
    (tol : ℝ) (electric : ℝ → ℝ → ℝ) (h : PulseHistory 10) : Prop
    extends Observed q.tested.cuts (σ.signals (Operation.powers b P u)) σ.meter q.k
      (SI.light*Λ) tol electric h where
  launch_pos : 0 < mass q.E σ.lab 0
  launch_le : mass q.E σ.lab 0 < (h.startupAbsorbed : ℝ)
  gain : 16.398 < h.fusion.total 10 / ((h.startupAbsorbed : ℝ) + (h.volume 1).aux.total 10)
  kinetic : 16.398 < h.fusion.total 10 / mass q.E σ.lab 0

theorem gain_record (pl : 0 < Λ) (pm : 0 ≤ P.A+10*N) (tr : Traced r' u)
    (th : Spatial.Thermal σ a.p P u) (a₀ : Absorbed Λ u (released v Λ a.p P u 10))
    (h : Observed q.tested.cuts (σ.signals (Operation.powers a.p P u)) σ.meter q.k
      (SI.light*Λ) tol electric l') :
    GainRecord q σ a.p P u tol electric l' := by
  have p := mul_pos Distributed.jouleUnit_pos (pow_pos pl 3)
  obtain ⟨d,j⟩ := start_joules pl tr th h
  have ht : (10:ℝ) ∈ Retain.I := by constructor <;> norm_num
  have r := recorded_release pl (Operation.cells_of_traces pm tr) h 10 ht
  have m := mul_pos (by norm_num : (0:ℝ)<50) a₀.count_pos
  constructor
  · exact h
  · rw [j]
    exact mul_pos p a₀.heat_pos
  · rw [j,d]
    exact mul_lt_mul_of_pos_left a₀.budget p
  · rw [Retain.zero_prefix (h.ledger.auxiliary 1 Retain.full_cut) ht,add_zero,d,
      lt_div_iff₀ (mul_pos p m),mul_left_comm]
    exact (mul_lt_mul_of_pos_left ((lt_div_iff₀ m).mp a₀.gain) p).trans_le r
  rw [j,lt_div_iff₀ (mul_pos p a₀.heat_pos),mul_left_comm]
  exact (mul_lt_mul_of_pos_left ((lt_div_iff₀ a₀.heat_pos).mp a₀.kinetic) p).trans_le r

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
