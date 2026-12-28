/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarApproxProbe

/-! # A diagonal sequence for an expanding family of metered runs -/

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

/-- A family with fixed input data and increasing length scale.
The approximation tolerance may vary and tends to zero. No convergence
of the stopped runs is part of the hypotheses. -/
structure Growing
    (r : ∀ n, MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
      (Sensors.radial _ d₀ F hi) angle W (budget n) (scale n) (amp n))
    (α : Fin 6 → ℝ) (M P : ℝ) : Prop where
  bounds : ∃ C₀, LaunchCap.Bounds w.v w.H C₀
  momentum : Q < L
  growing : Tendsto scale atTop atTop
  positive : ∀ n, 0 < scale n
  decay : Tendsto amp atTop (𝓝 0)
  mem : MemLp w.H 2 volume
  power : ∀ i, 0 ≤ α i
  law : angle = fun i s => α i/s^3
  fl : L ≤ F
  settings : SheetRun.Settings (Sensors.radial _ d₀ F hi) par M P L c
  shared : Shared x y M P

variable {r : ∀ n, MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
      (Sensors.radial _ d₀ F hi) angle W (budget n) (scale n) (amp n)}

/-- The diagonal errors are chosen only for a single probe. The
physical targets are fixed, so no simultaneous choice over uncountably
many observation points is needed. -/
theorem Growing.diagonal (ex : Growing r α M P) (a : PhysicalFace Ψ j)
    (q : AnglePoint) (ten : T ≤ 10) :
    ∃ (k : ℕ → MaxwellGroup.Kernel) (δ : ℕ → ℝ), ∃ u : ∀ n, StoppedRun w.v w.H x y (chargeUnit ε) 10 (by norm_num)
      par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi) (scale n) (k n) (r 0).run.meas (δ n) (amp n),
      Expanding u δ α 10 M P ∧
      Tendsto (fun n => ∫ t in Ioc 0 T,
        |probeCurrent T (chargeUnit ε) L (scale n) (u n).f Ψ j q t -
          meterProbe (r n) T Ψ j q t|) atTop (𝓝 0) := by
  let h (n : ℕ) := 1 / ((n:ℝ)+1)
  have zero : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have sel (n : ℕ) : ∃ k, ((r n).run.run k).time = 10 ∧ (r n).run.ε k ≤ h n ∧
      (∫ t in Ioc 0 T, |approxProbe (r n) T Ψ j q k t -
        meterProbe (r n) T Ψ j q t|) ≤ h n := by
    have pos : 0 < h n := by unfold h; positivity
    have g := (r n).run.sample.mono.tendsto_atTop
    obtain ⟨k,i,p,d⟩ := ((g.eventually (r n).run.full).and
      (((r n).run.thin.comp g).eventually_lt_const pos |>.and
        ((approxProbe_cost (r n) a q ten).eventually_lt_const pos))).exists
    exact ⟨_,i,p.le,d.le⟩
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
  exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) gap zero

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
