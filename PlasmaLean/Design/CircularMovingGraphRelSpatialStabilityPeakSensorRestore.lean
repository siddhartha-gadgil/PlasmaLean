/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSensorSample
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSensorGlobal

/-! # Restoration of the full solver sample from any uncut metered pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse
namespace CompleteRun

variable {F Λ tol : ℝ} {d : 0 ≤ P.A+T*N} {hi : Collision.A+7000 ≤ F}
    {s : Sensors} {r : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

/-- Every index keeps its own launched data, including index zero. A
regularization already reaching the prescribed time is unchanged. -/
structure Restoration (r : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol)
    (d : 0 ≤ P.A+T*N) (hi : Collision.A+7000 ≤ F) where
  runs : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L
    (Sensors.radial _ d F hi) Λ (r.k n) r.meas (r.ε n) tol
  launch : ∀ n, (runs n).w = (r.run n).w
  base : ∀ n, (runs n).base = (r.run n).base
  field : ∀ n, (runs n).u₀ = (r.run n).u₀
  background : ∀ n, (runs n).D = (r.run n).D
  retained : ∀ n, (r.run n).time = T →
    (runs n).time = (r.run n).time ∧ (runs n).u = (r.run n).u ∧ (runs n).f = (r.run n).f
  Y : Fin 6 → ℕ → Average.Spacetime → Space → ℝ
  sample : Sample (fun n => (runs n).time) (fun n => (runs n).f) T L (stopBudget P T N)
    (fun _ => 0) (Sensors.radial _ d F hi) P Y r.z r.g
  same : ∀ᶠ n in atTop, ∀ i, Y i n = r.Y i n

theorem restore (r : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol)
    (src : Mild.Source (charges e) T (P.loss+shift P) P.A N Q
      (combined P ((Sensors.radial _ d F hi).theta a.p) ((Sensors.radial _ d F hi).gain a.p P)))
    (pt : 0 < T) (ql : Q < L) (pq : P₀ ≤ Q) (fl : L ≤ F) :
    Nonempty (Restoration r d hi) := by
  choose w launch base field bg keep using
    fun n => (r.run n).recover src fl pt ql pq (r.pos n)
  have eq : ∀ᶠ n in atTop, (w n).time = (r.run n).time ∧ (w n).f = (r.run n).f :=
    r.full.mono fun n a => ⟨(keep n a).1,(keep n a).2.2⟩
  have bd (n) : P.A+(w n).time*N ≤ P.A+T*N :=
    add_le_add_right (mul_le_mul_of_nonneg_right (w n).le src.safe.growth) _
  obtain ⟨Y,obs,same⟩ := r.sample.replace (s':=Sensors.radial _ d F hi)
    (T:=fun n => (w n).time) (a:=fun n => (w n).source.prefix (w n).le)
    (ρ:=fun _ => P.loss+shift P) (M:=fun _ => P.A) (N:=fun _ => N) (Q:=fun _ => Q)
    (R:=fun _ => Λ*R) (p:=fun n => (w n).pos.le) (D:=fun n => (w n).D)
    (x₀:=fun n => (w n).w) (u₀:=fun n => (w n).u₀)
    (u:=fun n => prefixHistory (w n).le (w n).u) (f:=fun n => (w n).f)
    (fun n => (w n).pulse) (fun n => (w n).support) bd (fun _ => le_rfl)
    Rel.Transfer.Window.alphaGate_smooth.continuous (Rel.Transfer.Window.outerGate_smooth F).continuous eq
  exact ⟨⟨w,launch,base,field,bg,keep,Y,obs,same⟩⟩

end CompleteRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
