/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPrior

/-! # Removal of the three-dimensional momentum stop from isotropic local limits -/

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

theorem Run.envelope_split
    {k : MaxwellGroup.Kernel} {Λ δ J X w a : ℝ}
    {pw : 0 < w} {pl : 0 < Λ} {f₀ : Total}
    (r : Run v pw pl e T p P P₀ R N Q L s f₀ k h δ)
    (pt : 0 ≤ a) (le : a ≤ r.time)
    (early : ∀ t ∈ Icc 0 a, size k r.pos.le (prefixHistory r.le r.u) C₀ t ≤ X)
    (bound : ∀ t ∈ Icc 0 r.time, size k r.pos.le (prefixHistory r.le r.u) C₀ t ≤ J) :
    envelope Q (charges e) k r.pos.le (prefixHistory r.le r.u) r.time ≤
      Q + a*(‖charges e‖ * X) + (r.time-a)*(‖charges e‖ * J) := by
  let u := prefixHistory r.le r.u
  have ct := electricRate_cont (charges e) k r.pos.le u
  have lo := envelope_size (charges e) Q pt early
  have hi := intervalIntegral.integral_mono_on (μ:=volume) le
    (ct.intervalIntegrable a r.time) (intervalIntegrable_const (c:=‖charges e‖ * J))
    fun t ht => mul_le_mul_of_nonneg_left ((size_E k r.pos.le u C₀ t).trans
      (bound t (Icc_subset_Icc_left pt ht))) (norm_nonneg (charges e))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  refine le_trans (le_of_eq ?_) (add_le_add lo hi)
  change Q + (∫ s in (0:ℝ)..r.time, electricRate (charges e) k r.pos.le u s) =
    Q + (∫ s in (0:ℝ)..a, electricRate (charges e) k r.pos.le u s) +
      (∫ s in a..r.time, electricRate (charges e) k r.pos.le u s)
  rw [add_assoc,intervalIntegral.integral_add_adjacent_intervals
    (ct.intervalIntegrable _ _) (ct.intervalIntegrable _ _)]

theorem Prior.full {X : ℝ} (prior : Prior v e T p P P₀ R N Q L s h C₀ X)
    (px : 0 ≤ X) (slack : Q + T*(‖charges e‖ * X) < L)
    (bd : LaunchCap.Bounds v.v v.H C₀)
    (pt : 0 < T) (ql : Q < L) (sg : Pulse.Sample.Singular L rate)
    (r : ∀ n, Run v (pw n) (pΛ n) e T p P P₀ R N Q L
      s (f₀ n) (k n) h (δ n))
    (large : Tendsto Λ atTop atTop) (broad : Tendsto w atTop atTop)
    (thin : Tendsto (fun n => w n / Λ n) atTop (𝓝 0))
    (unit : ∀ n, (k n).UnitAt (ε n)) (pos : ∀ n, 0 < ε n) (ph : ∀ n, ε n ≤ 1)
    (lim : Tendsto ε atTop (𝓝 0)) (small : ∀ n, 0 < δ n)
    (cells : HasCells v.a s P T L Q f₀) :
    ∀ᶠ n in atTop, (r n).time = T ∧
      Mild.envelope Q (charges e) (k n) (r n).pos.le (prefixHistory (r n).le (r n).u)
        (r n).time < L := by
  obtain ⟨J,t₀,_,p₀,_,life⟩ := lifetime bd pt ql h sg P N e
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
    exact (hn (unit _) (small _) (r _)).1
  have reach (t : ℝ) (a : t < S) : ∀ᶠ n in atTop, t ≤ (r (g n)).time :=
    (v.eventually (lt_mem_nhds a)).mono fun _ ht => ht.le
  have early := prior (w:=w ∘ g) (Λ:=Λ ∘ g) (k:=k ∘ g) (δ:=δ ∘ g) (ε:=ε ∘ g)
    (pw:=fun n => pw (g n)) (pΛ:=fun n => pΛ (g n)) (f₀:=f₀ ∘ g) (fun j => r (g j))
    (large.comp m) (broad.comp m) (thin.comp m) (fun n => unit _)
    (fun n => pos _) (fun n => ph _) (lim.comp m) (fun n => small _)
    (cells.subseq (d.comp u)) S pS.2 reach
  let B := ‖charges e‖ * X
  let C := ‖charges e‖ * J
  have f (τ : ℝ) (a : τ ∈ Ioo 0 S) : L ≤ Q + τ*B + (S-τ)*C := by
    refine ge_of_tendsto (((v.sub_const τ).mul_const C).const_add (Q+τ*B)) ?_
    filter_upwards [late,reach τ a.2,early τ a] with n hn le init
    have last := (hit (g n)).resolve_right (fail (z n))
    exact last.ge.trans ((r (g n)).envelope_split a.1.le le init
      (hn (unit _) (small _) (r _)).2)
  have l : Tendsto (fun τ => Q + τ*B + (S-τ)*C) (𝓝[<] S) (𝓝 (Q+S*B)) := by
    simpa using (show Continuous (fun τ => Q + τ*B + (S-τ)*C) by
      fun_prop).continuousWithinAt (s := Iio S) (x := S) |>.tendsto
  have stop := ge_of_tendsto l (eventually_of_mem (Ioo_mem_nhdsLT ps) f)
  exact slack.not_ge (stop.trans (add_le_add_right (mul_le_mul_of_nonneg_right pS.2
    (mul_nonneg (norm_nonneg _) px)) _))

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
