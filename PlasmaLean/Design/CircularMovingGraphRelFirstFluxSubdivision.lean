/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxReadings

/-! # Uniform local control of cumulative observables -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

/-- Subdivide after fixing the additive error in the slope. Only
an estimate on short subintervals is needed. -/
theorem subdivide {G : ℝ → ℝ} (p : 0 ≤ T)
    (h : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ a ∈ Icc 0 T, ∀ b ∈ Icc a T,
      b-a < d → |G b - G a| ≤ (K+ε)*(b-a)) :
    |G T - G 0| ≤ K*T := by
  have bound (ε : ℝ) (q : 0 < ε) : |G T - G 0| ≤ (K+ε)*T := by
    obtain ⟨d,j,l⟩ := h ε q
    obtain ⟨n,r⟩ := exists_nat_gt (T/d)
    have z : (0:ℝ) < n := lt_of_le_of_lt (div_nonneg p j.le) r
    let u := T/n
    have k : 0 ≤ u := div_nonneg p z.le
    have e : (n:ℝ)*u = T := mul_div_cancel₀ T z.ne'
    have m : u < d := (div_lt_iff₀ z).mpr (((div_lt_iff₀ j).mp r).trans_eq (mul_comm _ _))
    have row (i : ℕ) (a : i ≤ n) : |G (i*u)-G 0| ≤ (K+ε)*(i*u) := by
      induction i with
      | zero => simp
      | succ i ih =>
        have b : ((i+1:ℕ):ℝ) * u ≤ T :=
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a) k).trans_eq e
        push_cast at b ⊢
        have w := l (i*u) ⟨by positivity,by linarith only [b,k]⟩
          ((i+1)*u) ⟨by linarith only [k],b⟩ (by linarith only [m])
        refine (abs_sub_le _ (G (i*u)) _).trans ?_
        exact (add_le_add w (ih (Nat.le_of_succ_le a))).trans_eq (by ring)
    simpa only [e] using row n le_rfl
  have l : Tendsto (fun ε : ℝ => (K+ε)*T) (𝓝[>] 0) (𝓝 (K*T)) := by
    have z : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using (z.const_add K).mul_const T
  apply ge_of_tendsto l
  filter_upwards [self_mem_nhdsWithin] with ε h
  exact bound ε h

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
