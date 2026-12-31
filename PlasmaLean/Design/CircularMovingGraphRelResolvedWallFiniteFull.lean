/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallFiniteBudget
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastScan
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSurvival

/-! # Removal of the momentum stop at a fixed launch -/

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

open LaunchCap Pulse RelJump
open Rel.Kernel.Local.Reaction
variable {τ β e T P₀ R N Q L C₀ X : ℝ} {P : Parameters}
    {v : Device τ β} {p : 0 ≤ T} {s : Sensors}
    {δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
    {w Λ : ℝ} {pw : 0 < w} {pl : 0 < Λ} {f₀ : Total}
    {α : ℕ → Fin 6 → ℝ} {cut : (Fin 6 → ℝ) → ℝ}

open SheetRun Pulse.Retarded Pulse.Retarded.Tail

open Pulse.Discrepancy.Exterior Pulse.Exterior Column
open Pulse.Discrepancy Pulse.Transport Pulse.Discrepancy.Comparison

/-- With a single launch fixed, rapid scattering on charged slots forces
the full horizon and strict slack at the endpoint. The small regularizations
are allowed to vary along the sequence of angular strengths. -/
theorem FixedCommon.rapid_full
    (prior : FixedCommon v pw pl e T p P P₀ R N Q L s (fun a => ∀ i, 0 ≤ a i) C₀ X cut)
    (px : 0 ≤ X) (slack : Q + T*(‖charges e‖ * X) < L)
    (bd : LaunchCap.Bounds v.v v.H C₀) (ql : Q < L) (pq : 1 ≤ Q) (hq : P₀ ≤ Q)
    (ha : ∀ n i, 0 ≤ α n i) (low : ∀ n, δ n ≤ cut (α n))
    (r : ∀ n, Run v pw pl e T p P P₀ R N Q L s f₀ (k n) (cube_meas (α n)) (δ n))
    (rapid : ∀ i, charges e i ≠ 0 → Tendsto (fun n => α n i) atTop atTop)
    (unit : ∀ n, (k n).UnitAt (ε n)) (lim : Tendsto ε atTop (𝓝 0))
    (small : ∀ n, 0 < δ n) (thin : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ n in atTop, (r n).time = T ∧
      Mild.envelope Q (charges e) (k n) (r n).pos.le (prefixHistory (r n).le (r n).u)
        (r n).time < L := by
  obtain ⟨J,t₀,η,p₀,pη,life⟩ := prior
  have hit (n : ℕ) := (r n).stop.endpoint
  by_contra bad
  obtain ⟨φ,d,fail⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  obtain ⟨S,pS,z,u,limit⟩ := isCompact_Icc.tendsto_subseq
    (fun j => show (r (φ j)).time ∈ Icc 0 T from ⟨(r _).pos.le,(r _).le⟩)
  let g := φ ∘ z
  have m := (d.comp u).tendsto_atTop
  have v : Tendsto (fun j => (r (g j)).time) atTop (𝓝 S) := limit
  have cost (n : ℕ) := life _ (ha n) (unit n) (small n) (low n) (r n)
  have ps : 0 < S := p₀.trans_le (ge_of_tendsto v (Eventually.of_forall fun j =>
    (cost (g j)).1))
  have reach (t : ℝ) (a : t < S) : ∀ᶠ n in atTop, t ≤ (r (g n)).time :=
    (v.eventually (lt_mem_nhds a)).mono fun _ ht => ht.le
  have early (a : ℝ) (h : a ∈ Ioo 0 S) : ∀ᶠ j in atTop, ∀ t ∈ Icc 0 a,
      size (k (g j)) (r (g j)).pos.le (prefixHistory (r (g j)).le (r (g j)).u) C₀ t ≤ X := by
    have ceil : Run.Bounded (pw:=fun _ => pw) (pΛ:=fun _ => pl)
        (f₀:=fun _ => f₀) (k:=k ∘ g) (δ:=δ ∘ g) (h:=fun j => cube_meas (α (g j)))
        (fun j => r (g j)) J := by
      refine Eventually.of_forall fun j t ht y => ?_
      exact (observe_pair _ (r (g j)).pos.le _ (r (g j)).D
        (r (g j)).pulse.evolution.field.real (bd.background (unit _) (r (g j)).background)
        t y).trans ((cost _).2.1 t ht)
    have high := Run.rapid_scan (α:=α ∘ g) (ε:=ε ∘ g) (k:=k ∘ g) (δ:=δ ∘ g)
      (fun j => r (g j)) ceil ql pq hq (fun i h => (rapid i h).comp m)
      (fun _ => unit _) (lim.comp m) (fun _ => small _) (thin.comp m) reach h η pη
    filter_upwards [reach a h.2,high] with n le cap
    exact (cost (g n)).2.2 a h.1 le cap
  let B := ‖charges e‖ * X
  let C := ‖charges e‖ * J
  have f (τ : ℝ) (a : τ ∈ Ioo 0 S) : L ≤ Q + τ*B + (S-τ)*C := by
    refine ge_of_tendsto (((v.sub_const τ).mul_const C).const_add (Q+τ*B)) ?_
    filter_upwards [reach τ a.2,early τ a] with n le init
    have last := (hit (g n)).resolve_right (fail (z n))
    exact last.ge.trans ((r (g n)).envelope_split a.1.le le init
      (cost (g n)).2.1)
  have l : Tendsto (fun τ => Q + τ*B + (S-τ)*C) (𝓝[<] S) (𝓝 (Q+S*B)) := by
    simpa using (show Continuous (fun τ => Q + τ*B + (S-τ)*C) by
      fun_prop).continuousWithinAt (s := Iio S) (x := S) |>.tendsto
  have stop := ge_of_tendsto l (eventually_of_mem (Ioo_mem_nhdsLT ps) f)
  exact slack.not_ge (stop.trans (add_le_add_right (mul_le_mul_of_nonneg_right pS.2
    (mul_nonneg (norm_nonneg _) px)) _))

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
