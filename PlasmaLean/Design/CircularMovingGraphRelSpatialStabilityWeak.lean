/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityStopped

/-! # A common continuation radius for every neutral relative launch -/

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

/-- A small amplitude works uniformly for a fixed set of sensor,
scattering and truncation parameters. Each launch is retained at
every stage of the regularization and in the weak limit. -/
theorem Prior.neutral {X : ℝ}
    (prior : Prior v H x y e T p P P₀ R N Q L (Sensors.radial _ pN F hi) h C₀ X)
    (px : 0 ≤ X) (slack : Q + T*(‖charges e‖ * X) < L)
    (bd : LaunchCap.Bounds v H C₀) (w : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pt : 0 < T) (ql : Q < L) (pl : 0 < L) (l : L ≤ F) (sg : Pulse.Sample.Singular L rate)
    (ct : ∀ i, ContinuousOn (rate i) (Ioi 0)) (pr : ∀ i, ∀ v > 0, 0 ≤ rate i v)
    (m : MemLp H 2 volume) (hH : Measurable H)
    (r : ∀ Λ, 0 < Λ → ∃ u u₀, Initialized v H x y e 1 P.A P₀ R Λ u u₀ ∧
      ∀ {amp : ℝ} {w' : Total}, amp ≤ 1 → Stability.Neutral (charges e) amp u w' →
      ∀ k : MaxwellGroup.Kernel, ∀ δ > 0,
      ∃ v' : StoppedRun v H x y e T p P P₀ R N Q L
        (Sensors.radial _ pN F hi) Λ k h δ amp, v'.w = w') :
    ∃ σ ∈ Ioc (0:ℝ) 1, ∀ᶠ Λ : ℝ in atTop,
      ∃ u u₀, Initialized v H x y e 1 P.A P₀ R Λ u u₀ ∧
      ∀ {amp : ℝ} {w' : Total}, amp ∈ Icc (0:ℝ) σ → Stability.Neutral (charges e) amp u w' →
      ∃ v' : CompleteRun v H x y e T p P P₀ R N Q L
        (Sensors.radial _ pN F hi) rate Λ amp, ∀ n, (v'.run n).w = w' := by
  let ε (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have pe (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have ph (n : ℕ) : ε n ≤ 1 := by
    unfold ε
    rw [div_le_iff₀ (by positivity),one_mul]
    exact le_add_of_nonneg_left (by positivity)
  have thin : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let k (n : ℕ) := MaxwellGroup.Kernel.regularizer (pe n)
  have unit (n : ℕ) : (k n).UnitAt (ε n) := MaxwellGroup.Kernel.regularizer_unit _
  obtain ⟨M,pM,σ,pσ,pass⟩ := prior.uniform_continuation px slack bd w pt ql sg
  refine ⟨σ,pσ,?_⟩
  filter_upwards [eventually_ge_atTop M,coil_clearance v T] with Λ large clear
  have pΛ := pM.trans_le large
  obtain ⟨u,u₀,init,make⟩ := r Λ pΛ
  refine ⟨u,u₀,init,?_⟩
  intro amp w' hA change
  choose run law₀ using (fun n => make (hA.2.trans pσ.2) change (k n) (ε n) (pe n))
  have same (n) : (run n).w = (run 0).w := (law₀ n).trans (law₀ 0).symm
  have full : ∀ᶠ n in atTop, (run n).time = T := by
    filter_upwards [thin.eventually (gt_mem_nhds pσ.1)] with n hn
    have u : ε n ∈ Ioc (0:ℝ) σ := ⟨pe n,hn.le⟩
    exact (pass Λ large amp hA _ u _ u _ (unit n) (run n)).1
  have reach (t : ℝ) (ht : t < T) : ∀ᶠ n in atTop, t ≤ (run n).time :=
    full.mono fun n hn => ht.le.trans_eq hn.symm
  have cs : Measurable (H ∘ Dilation.back Λ) :=
    hH.comp (show Measurable (Dilation.back Λ) from
      ((continuous_const (y:=Λ⁻¹)).smul (continuous_id (X:=Space))).measurable)
  obtain ⟨Y,z,g,J,sample,law,energy⟩ := StoppedRun.global_energy_solution (RelBackground.scaled_mem pΛ m)
    cs thin bd run same unit ph ct pr pe pl pt reach sg thin
  have raw := sample.raw_energy law energy pt.le l
  have total := raw.complete (RelBackground.scaled_mem pΛ m)
    (fun _ ht => w.coil_change _ run sample law pe pΛ clear ht)
  exact ⟨⟨h,ε,k,pe,ph,thin,unit,run,full,Y,z,g,J,sample,law,law.whole l,energy,raw,total⟩,law₀⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
