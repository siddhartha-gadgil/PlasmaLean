/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedCompleteRun

/-! # A full weak pulse on every sufficiently large dilation -/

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
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₀ C₁ : ℝ}


variable {pN : 0 ≤ P.A+T*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
    {h : ∀ i, Measurable (rate i)}

theorem Prior.complete {X : ℝ}
    (prior : Prior v H x y e T p P P₀ R N Q L (Sensors.radial _ pN F hi) h C₀ X)
    (px : 0 ≤ X) (slack : Q + T*(‖charges e‖ * X) < L)
    (bd : LaunchCap.Bounds v H C₀) (w : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pt : 0 < T) (ql : Q < L) (pl : 0 < L) (l : L ≤ F) (sg : Pulse.Sample.Singular L rate)
    (ct : ∀ i, ContinuousOn (rate i) (Ioi 0)) (pr : ∀ i, ∀ v > 0, 0 ≤ rate i v)
    (m : MemLp H 2 volume) (hH : Measurable H)
    (r : ∀ Λ : ℝ, 0 < Λ → ∀ (k : ℕ → MaxwellGroup.Kernel) (δ : ℕ → ℝ), (∀ n, 0 < δ n) →
      Nonempty (∀ n, StoppedRun v H x y e T p P P₀ R N Q L
        (Sensors.radial _ pN F hi) Λ (k n) h (δ n))) :
    ∀ᶠ Λ : ℝ in atTop, Nonempty (CompleteRun v H x y e T p P P₀ R N Q L
      (Sensors.radial _ pN F hi) rate Λ) := by
  let ε (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have pe (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have ph (n : ℕ) : ε n ≤ 1 := by
    unfold ε
    rw [div_le_iff₀ (by positivity),one_mul]
    exact le_add_of_nonneg_left (by positivity)
  have thin : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let k (n : ℕ) := MaxwellGroup.Kernel.regularizer (pe n)
  have unit (n : ℕ) : (k n).UnitAt (ε n) := MaxwellGroup.Kernel.regularizer_unit _
  have pass := prior.survives px slack bd w pt ql sg unit thin ph pe thin
  filter_upwards [pass,eventually_gt_atTop (0:ℝ),coil_clearance v T] with Λ span pΛ clear
  obtain ⟨run⟩ := r Λ pΛ k ε pe
  have full := span.mono fun n hn => hn (run n)
  have reach (t : ℝ) (ht : t < T) : ∀ᶠ n in atTop, t ≤ (run n).time :=
    full.mono fun n hn => ht.le.trans_eq hn.symm
  have cs : Measurable (H ∘ Dilation.back Λ) :=
    hH.comp (show Measurable (Dilation.back Λ) from
      ((continuous_const (y:=Λ⁻¹)).smul (continuous_id (X:=Space))).measurable)
  obtain ⟨Y,z,g,J,sample,law,energy⟩ := StoppedRun.global_energy_solution (RelBackground.scaled_mem pΛ m)
    cs thin bd run (fun n => (common_launch (P := P) (run n).initial (run 0).initial).1)
    unit ph ct pr pe pl pt reach sg thin
  have raw := sample.raw_energy law energy pt.le l
  have total := raw.complete (RelBackground.scaled_mem pΛ m)
    (fun _ ht => w.coil_change _ run sample law pe pΛ clear ht)
  exact ⟨⟨h,ε,k,pe,ph,thin,unit,run,full,Y,z,g,J,sample,law,law.whole l,energy,raw,total⟩⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
