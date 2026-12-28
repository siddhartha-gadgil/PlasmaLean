/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnarBall

/-! # The metered absolute charge inventory tends to its planar column -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening
open Conduction.Transit

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}


variable {amp scale budget : ℕ → ℝ} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}

variable {r : ∀ n, MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
      (Sensors.radial _ d₀ F hi) angle W (budget n) (scale n) (amp n)}



theorem Growing.stock_diagonal (ex : Growing r α M P)
    {J : Set Space} (compact : IsCompact J)
    (p : Space) (ten : T < 10) :
    ∃ (k : ℕ → MaxwellGroup.Kernel) (δ : ℕ → ℝ), ∃ u : ∀ i, StoppedRun w.v w.H x y (chargeUnit ε) 10 (by norm_num)
      par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi) (scale i) (k i) (r 0).run.meas (δ i) (amp i),
      Expanding u δ α 10 M P ∧
      Tendsto (fun i => |amount T L J (scale i • p) (u i).f -
        meteredAmount (r i) T J (scale i • p)|) atTop (𝓝 0) := by
  let h (i : ℕ) := 1 / ((i:ℝ)+1)
  have zero : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have sel (i : ℕ) : ∃ k, ((r i).run.run k).time = 10 ∧ (r i).run.ε k ≤ h i ∧
      |amount T L J (scale i • p) ((r i).run.run k).f -
        meteredAmount (r i) T J (scale i • p)| ≤ h i := by
    have pos : 0 < h i := by unfold h; positivity
    have g := (r i).run.sample.mono.tendsto_atTop
    have lim := tendsto_iff_dist_tendsto_zero.mp
      (amount_approximation (r i) ten compact (scale i • p))
    obtain ⟨k,l,a,b⟩ := ((g.eventually (r i).run.full).and
      (((r i).run.thin.comp g).eventually_lt_const pos |>.and (lim.eventually_lt_const pos))).exists
    rw [Real.dist_eq] at b
    exact ⟨_,l,a.le,b.le⟩
  choose φ m thick gap using sel
  let K n := (r n).run.k (φ n)
  let δ n := (r n).run.ε (φ n)
  have pos (n) : 0 < δ n := (r n).run.pos _
  have dl : Tendsto δ atTop (𝓝 0) := squeeze_zero (fun n => (pos n).le) thick zero
  have pl : 0 < L := (by norm_num : (0:ℝ)<215000).trans_le
    ((le_max_left _ _).trans (ex.shared.reach.trans ex.settings.hl))
  refine ⟨K,δ,fun n => (r n).run.run (φ n),?_,?_⟩
  · exact ⟨ex.bounds,by norm_num,ex.momentum,ex.growing,ex.positive,
      fun n => (r n).run.unit _,fun n => (r n).run.le _,dl,pos,dl,ex.decay,ex.mem,
      ex.power,ex.law,ex.fl,ex.settings,ex.shared.inner,ex.shared.outer,pl,
      fun s hs => .of_forall (fun n => hs.le.trans_eq (m n).symm)⟩
  exact squeeze_zero (fun _ => abs_nonneg _) gap zero

private theorem nearby_column {a b : ℕ → ℝ} {x : ℝ}
    (h : Tendsto a atTop (𝓝 x)) (d : Tendsto (fun n => |a n - b n|) atTop (𝓝 0)) :
    Tendsto b atTop (𝓝 x) := by
  have q := (tendsto_iff_dist_tendsto_zero.mp h).add d
  rw [zero_add] at q
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) q
  rw [← Real.dist_eq,dist_comm (a n) (b n),add_comm]
  exact dist_triangle _ _ _

theorem Growing.inner_column (ex : Growing r α M P)
    (short : T ∈ Ioo (0:ℝ) 10) (length : 2*T+2 ≤ Z)
    {J : Set Space} (compact : IsCompact J)
    (wide : ∀ x ∈ J, |⟪x,outward w.Ψ w.i q⟫| + T ≤ Z)
    (u : Realization T (chargeUnit ε) M P D Z L w.a.p par angle
      (step (components w.Ψ w.i w.v.F q) (components w.Ψ w.i w.v.G q))
      (plasmaSeed x (chargeUnit ε)) (plasmaSeed y (chargeUnit ε))) :
    Tendsto (fun n => meteredAmount (r n) T J (scale n • movedPoint w.Ψ w.i q))
      atTop (𝓝 (Transit.column T J (outward w.Ψ w.i q) (Transit.profile u))) := by
  obtain ⟨k,δ,seq,b,lim⟩ := ex.stock_diagonal compact (movedPoint w.Ψ w.i q) short.2
  exact nearby_column (b.inner_column short short.2.le length compact wide u) lim


theorem Growing.outer_column (ex : Growing r α M P)
    (short : T ∈ Ioo (0:ℝ) 10) (length : 2*T+2 ≤ Z)
    {J : Set Space} (compact : IsCompact J)
    (wide : ∀ x ∈ J, |⟪x,outward w.Ψ w.o q⟫| + T ≤ Z)
    (u : Realization T (chargeUnit ε) M P D Z L w.a.p par angle
      (step (components w.Ψ w.o w.v.G q) (components w.Ψ w.o (w.H+w.v.correction.Y) q))
      (plasmaSeed y (chargeUnit ε)) (vacuumSeed (charges (chargeUnit ε)))) :
    Tendsto (fun n => meteredAmount (r n) T J (scale n • movedPoint w.Ψ w.o q))
      atTop (𝓝 (Transit.column T J (outward w.Ψ w.o q) (Transit.profile u))) := by
  obtain ⟨k,δ,seq,b,lim⟩ := ex.stock_diagonal compact (movedPoint w.Ψ w.o q) short.2
  exact nearby_column (b.outer_column short short.2.le length compact wide u) lim

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
