/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformBudget
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSurvival

/-! # Uniform continuation to the end of the pulse -/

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
variable {τ β c e T P₀ R N Q L F S C₀ : ℝ} {P : Parameters}
    {v : Device τ β} {p : 0 ≤ T} {s : Sensors} {d : 0 ≤ P.A+T*N}
    {hi : Rel.Collision.A+7000 ≤ F} {rate : Fin 6 → ℝ → ℝ}
    {h : ∀ i, Measurable (rate i)} {δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
variable {Λ w : ℕ → ℝ} {pw : ∀ n, 0 < w n} {pΛ : ∀ n, 0 < Λ n} {f₀ : ℕ → Total}

open SheetRun Pulse.Retarded Pulse.Retarded.Tail
variable {A : ℝ}

open Pulse.Discrepancy.Exterior Pulse.Exterior Column
open Pulse.Discrepancy Pulse.Transport Pulse.Discrepancy.Comparison

theorem Common.full {X : ℝ} {rates : RateSet} {cut : (Fin 6 → ℝ) → ℝ}
    (prior : Common v e T p P P₀ R N Q L (Sensors.radial _ d F hi) rates C₀ X cut)
    (px : 0 ≤ X) (slack : Q + T*(‖charges e‖ * X) < L)
    (u₀ : Mollifier.Traces v) (bd : LaunchCap.Bounds v.v v.H C₀)
    (ql : Q < L) (pq : 1 ≤ Q) {α : ℕ → Fin 6 → ℝ}
    (ha : ∀ n, rates (α n)) (low : ∀ n, δ n ≤ cut (α n))
    (r : ∀ n, Run v (pw n) (pΛ n) e T p P P₀ R N Q L
      (Sensors.radial _ d F hi) (f₀ n) (k n) (cube_meas (α n)) (δ n))
    (large : Tendsto Λ atTop atTop) (broad : Tendsto w atTop atTop)
    (thin : Tendsto (fun n => w n / Λ n) atTop (𝓝 0))
    (unit : ∀ n, (k n).UnitAt (ε n)) (pos : ∀ n, 0 < ε n)
    (lim : Tendsto ε atTop (𝓝 0)) (small : ∀ n, 0 < δ n)
    (cells : HasCells v.a (Sensors.radial _ d F hi) P T L Q f₀) :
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
  have late := (large.comp m).eventually life
  have ps : 0 < S := by
    refine p₀.trans_le (ge_of_tendsto v ?_)
    filter_upwards [late] with n hn
    exact (hn _ (ha _) (unit _) (small _) (low _) (r _)).1
  have reach (t : ℝ) (a : t < S) : ∀ᶠ n in atTop, t ≤ (r (g n)).time :=
    (v.eventually (lt_mem_nhds a)).mono fun _ ht => ht.le
  have early (a : ℝ) (h : a ∈ Ioo 0 S) : ∀ᶠ j in atTop, ∀ t ∈ Icc 0 a,
      size (k (g j)) (r (g j)).pos.le (prefixHistory (r (g j)).le (r (g j)).u) C₀ t ≤ X := by
    have ceil : Run.Bounded (pw:=fun j => pw (g j)) (pΛ:=fun j => pΛ (g j))
        (f₀:=f₀ ∘ g) (k:=k ∘ g) (δ:=δ ∘ g) (h:=fun j => cube_meas (α (g j)))
        (fun j => r (g j)) J := by
      filter_upwards [late] with j hj t ht y
      exact (observe_pair _ (r (g j)).pos.le _ (r (g j)).D
        (r (g j)).pulse.evolution.field.real (bd.background (unit _) (r (g j)).background)
        t y).trans ((hj _ (ha _) (unit _) (small _) (low _) (r _)).2.1 t ht)
    have high := Run.drifting_scan (pw:=fun j => pw (g j)) (pΛ:=fun j => pΛ (g j))
      (f₀:=f₀ ∘ g) (k:=k ∘ g) (δ:=δ ∘ g) (ε:=ε ∘ g) (h:=fun j => cube_meas (α (g j)))
      (fun j => r (g j)) u₀ ceil ql pq (broad.comp m) (thin.comp m)
      (fun _ => unit _) (fun _ => pos _) (lim.comp m) (fun _ => small _)
      (cells.subseq (d.comp u)) pS.2 reach h η pη
    filter_upwards [late,reach a h.2,high] with n hn le cap
    exact (hn _ (ha _) (unit _) (small _) (low _) (r _)).2.2 a h.1 le cap
  let B := ‖charges e‖ * X
  let C := ‖charges e‖ * J
  have f (τ : ℝ) (a : τ ∈ Ioo 0 S) : L ≤ Q + τ*B + (S-τ)*C := by
    refine ge_of_tendsto (((v.sub_const τ).mul_const C).const_add (Q+τ*B)) ?_
    filter_upwards [late,reach τ a.2,early τ a] with n hn le init
    have last := (hit (g n)).resolve_right (fail (z n))
    exact last.ge.trans ((r (g n)).envelope_split a.1.le le init
      (hn _ (ha _) (unit _) (small _) (low _) (r _)).2.1)
  have l : Tendsto (fun τ => Q + τ*B + (S-τ)*C) (𝓝[<] S) (𝓝 (Q+S*B)) := by
    simpa using (show Continuous (fun τ => Q + τ*B + (S-τ)*C) by
      fun_prop).continuousWithinAt (s := Iio S) (x := S) |>.tendsto
  have stop := ge_of_tendsto l (eventually_of_mem (Ioo_mem_nhdsLT ps) f)
  exact slack.not_ge (stop.trans (add_le_add_right (mul_le_mul_of_nonneg_right pS.2
    (mul_nonneg (norm_nonneg _) px)) _))

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
