/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathForce

/-! # Both endpoints of a marked interval recover the same compensation -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ} {z : Book} {v w : I}

/-- Right endpoint of the half-open interval containing the time. -/
def following (n : ℕ) (t : ℝ) := tick n ⌈t * (n+1)⌉₊

theorem following_eq {j : ℕ} (h : j < 10*(n+1))
    (k : t ∈ Ioc (instant (tick n j)) (instant (tick n (j+1)))) :
    following n t = tick n (j+1) := by
  rw [tick_time h.le,tick_time h] at k
  have e : ⌈t * (n+1)⌉₊ = j+1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _),Nat.succ_sub_one]
    exact ⟨(div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp k.1,
      (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp k.2⟩
  rw [following,e]

theorem following_gap (n : ℕ) (v : t ∈ I) :
    dist (instant (following n t)) t ≤ 1 / (n+1:ℝ) := by
  have k : ⌈t * (n+1)⌉₊ ≤ 10*(n+1) := by
    rw [Nat.ceil_le]
    push_cast
    exact mul_le_mul_of_nonneg_right v.2 (by positivity)
  have e : 0 < (n:ℝ)+1 := by positivity
  have q : 0 ≤ t := v.1
  rw [following,tick_time k,Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ e).mpr (Nat.le_ceil _))),
    sub_le_iff_le_add,div_le_iff₀ e,add_mul,div_mul_cancel₀ _ e.ne',add_comm (1:ℝ)]
  exact (Nat.ceil_lt_add_one (show 0 ≤ t * ((n:ℝ)+1) by positivity)).le

theorem following_time (v : t ∈ I) :
    Tendsto (fun n : ℕ => instant (following (2^n) t)) atTop (𝓝 t) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => following_gap _ v)
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2)))

/-- The weight paid for the absolute force on each occupation interval. -/
def discrepancy (u : Transition.Jet State) (n : ℕ) (z : Marked) :=
  remainder u (tick n (⌈z.2.1 * (n+1)⌉₊ - 1)) (tick n ⌈z.2.1 * (n+1)⌉₊) z.1

theorem discrepancy_eq (u : Transition.Jet State) (n : ℕ) (z : Marked) :
    discrepancy u n z = remainder u (preceding n z.2.1) (following n z.2.1) z.1 := by
  unfold discrepancy preceding following
  rfl

theorem select_interval_meas (f : ℕ → Book → ℝ)
    (k : ∀ a, Measurable (f a)) (n : ℕ) :
    Measurable (fun z : Marked => f ⌈z.2.1 * (n+1)⌉₊ z.1) := by
  have e : Measurable (fun q : Book × ℕ => f q.2 q.1) :=
    measurable_from_prod_countable_left k
  have m : Measurable (fun q : Marked => q.2.1 * (n+1)) :=
    (measurable_fst.comp measurable_snd).mul measurable_const
  exact e.comp (measurable_fst.prodMk (Measurable.nat_ceil m))

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

theorem discrepancy_meas (j : u ∈ tests y i) (n : ℕ) :
    Measurable (discrepancy u n) := by
  unfold discrepancy
  exact select_interval_meas (fun k => remainder u (tick n (k-1)) (tick n k))
    (fun k => p.remainder_meas j (tick n (k-1)) (tick n k)) n

/-- Continuity of the true compensator suffices. No moment of order
greater than one is needed for the integrated drift. -/
theorem discrepancy_limit (j : u ∈ tests y i) :
    ∀ᵐ z ∂Q, Tendsto (fun n : ℕ => discrepancy u (2^n) z) atTop (𝓝 0) := by
  filter_upwards [p.time,p.lift (p.primitive j),p.lift p.continuous_paths] with z e h k
  have v : z.2.1 ∈ I := ⟨e.1.le,e.2⟩
  let x := compensatedAt u z.2.1 z.1 - corrected u first z.1
  have l (f : ℕ → Stamp) (t : Tendsto (fun n => instant (f n)) atTop (𝓝 z.2.1)) :
      Tendsto (fun n => change u (f n) z.1) atTop (𝓝 x) ∧
      Tendsto (fun n => u.1 (z.1 (f n))) atTop (𝓝 (u.1 (travel z.1 z.2.1))) := by
    have d : Tendsto (fun n => instant (f n)) atTop (𝓝[I] z.2.1) := tendsto_nhdsWithin_iff.mpr
      ⟨t,Eventually.of_forall fun n => (f n).property⟩
    refine ⟨?_,?_⟩
    · simp only [change,h.2,x]
      exact ((h.1 _ v).tendsto.comp d).sub_const (compensatedAt u (instant first) z.1)
    simp only [← k.2]
    exact ((p.regularity j).1.tendsto _).comp ((k.1 _ v).tendsto.comp d)
  have r := l _ (approach_time v)
  have s := l _ (following_time v)
  have a := (slope_cont.tendsto _).comp (r.1.prodMk_nhds r.1)
  have b := (slope_cont.tendsto _).comp ((r.1.add (s.2.sub r.2)).prodMk_nhds s.1)
  simpa only [discrepancy_eq,remainder,predictableSlope,approach,Function.comp_def,sub_self,add_zero,norm_zero] using (a.sub b).norm

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
