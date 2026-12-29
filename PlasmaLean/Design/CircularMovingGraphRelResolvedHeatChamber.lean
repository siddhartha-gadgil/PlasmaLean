/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatPair

/-! # No boundary contribution to thermal carrier balances -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
open Spatial Cuts PhotonCost Withdrawal
namespace Removal
open Distributed MeteredRun
open scoped Interval
open Conduction Planar.Kinetic MaxwellGroup Bath.Burn.Retain
namespace Pair

variable {τ β c e M w Λ L F t A B C : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S₀ : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b₀ : Family J x e M 10} {U : ℝ → Space → Cell}

variable {ρ ε K Δ : ℝ} {α : Fin 6 → ℝ} {D : Set Space}
    {b : Family J x (chargeUnit ε) M 10}
    {d : BalancedPulse b W S₀ w Λ L F hi rate} (r : Measurement d)

theorem regional (h : Envelope v Λ D r.cells) (ht : t ∈ Retain.I) {f : Cell → ℝ}
    (z : f 0 = 0) :
    (∫ a in vesselSI v Λ, f (phase r t a)) = rateSum r.cells f t := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro a i
  have k : phase r t a = 0 := h.vanish t ht a (fun n => i (h.isolated.inside n))
  rw [k,z]

theorem balance : ∃ M, Balance (vesselSI v Λ) 10 M (stock r) (input r) (flow r) := by
  obtain ⟨_,a⟩ := r.system.energy 2
  obtain ⟨_,b⟩ := r.system.energy 3
  exact ⟨_,Balance.add (vessel_meas v Λ) a b⟩

def decrease (t : ℝ) := rateSum r.cells Withdrawal.carriers 0 - rateSum r.cells Withdrawal.carriers t
def supplied (t : ℝ) := ∫ z in vesselSI v Λ, input r t z

theorem chamber (h : Envelope v Λ D r.cells) (ht : t ∈ Retain.I) :
    Withdrawal.scale * decrease r t = -(∫ u in (0:ℝ)..t, supplied r u) := by
  obtain ⟨_,a⟩ := balance r
  have u : (0:ℝ) ∈ Retain.I := by norm_num [Retain.I]
  have j := contained a (vessel_open v _) h.compact h.isolated.inside
    (fun _ => off r h) u ht
  simp only [stock_eq,integral_const_mul,regional r h ht Withdrawal.carriers_zero,
    regional r h u Withdrawal.carriers_zero] at j
  rw [decrease,mul_sub]
  exact (neg_sub _ _).symm.trans (congrArg Neg.neg j)

theorem supply_int : IntegrableOn (supplied r) Retain.I := by
  obtain ⟨M,p⟩ := balance r
  have u : StronglyMeasurable (supplied r) :=
    p.measurable.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (vesselSI v Λ))
  apply IntegrableOn.of_bound measure_Icc_lt_top u.aestronglyMeasurable
    (M * volume.real (vesselSI v Λ))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact norm_setIntegral_le_of_norm_le_const_ae
    (lt_top_iff_ne_top.mpr (vessel_finite v (mul_pos light_pos d.length))) (p.source t ht)

end Pair

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
