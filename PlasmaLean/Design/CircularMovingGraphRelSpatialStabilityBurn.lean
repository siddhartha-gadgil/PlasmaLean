/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityWeak
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityDensity

/-! # Full ten-second dynamics for all sufficiently small neutral perturbations -/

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


/-- Existence and energy identities for a full relative density ball at
fixed charge neutrality. The reference Maxwell field is unchanged at
launch. No uniqueness of weak solutions is assumed. -/
def Stability.Burn (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space) (e T : ℝ) (p : 0 ≤ T) : Prop :=
  ∃ (P : Parameters) (P₀ R N Q : ℝ), Mild.Column.Shared x y P.A P₀ ∧
    P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧ 0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
    ∃ d : 0 ≤ P.A+T*N, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ᶠ L : ℝ in atTop, Q < L ∧ ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
    ∃ σ ∈ Ioc (0:ℝ) 1, ∀ᶠ Λ : ℝ in atTop,
      ∃ w u₀, Initialized v H x y e 1 P.A P₀ R Λ w u₀ ∧
      ∀ {amp : ℝ} {w' : Total}, amp ∈ Icc (0:ℝ) σ → Stability.Neutral (charges e) amp w w' →
      ∃ u : CompleteRun v H x y e T p P P₀ R N Q L
          (Sensors.radial _ d F hi) (fun i s => α i/s^3) Λ amp, ∀ n, (u.run n).w = w'

/-- The radius is chosen after the rate coefficients and sensors but
before the scale and the perturbation. -/
theorem ControlledBurn.neutral (b : ControlledBurn x y v H e T p) (pt : 0 < T) (ten : T ≤ 10)
    (w : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (bd : LaunchCap.Bounds v H C₀) (m : MemLp H 2 volume) (ch : Continuous H)
    (far : Tendsto H (cocompact Space) (𝓝 0)) :
    Stability.Burn x y v H e T p := by
  obtain ⟨P,P₀,R,N,Q,s,hc,hq,hp,h₀,hr,hn,hQ,d,r⟩ := b.neutral_stopped pt
  obtain ⟨_,_,D,_,_,_,_,trace⟩ := SheetRun.calibration w x y
  refine ⟨P,P₀,R,N,Q,s,hc,hq,hp,h₀,hr,hn,hQ,d,?_⟩
  intro α pos
  let rate (i : Fin 6) (v : ℝ) := α i / v^3
  have h (i) : Measurable (rate i) := by unfold rate; fun_prop
  let U := Column.referenceCap e P.A P₀ D 10 P
  let A := max 1 (max Q U)
  have qa : Q ≤ A := (le_max_left ..).trans (le_max_right ..)
  have ac : U ≤ A := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨X,px,prior⟩ := StoppedRun.prior bd w pt ten m ch far pos rfl h s hc hq
    trace hQ hn (le_max_left ..) qa ac d R
  filter_upwards [eventually_ge_atTop A,eventually_gt_atTop Q,
    eventually_gt_atTop (Q+T*(‖charges e‖ * X))] with L ha ql slack
  refine ⟨ql,?_⟩
  intro F fl hi
  obtain ⟨ct,pr,sg⟩ := SheetRun.cube_rates pos (show rate = _ from rfl) L
  apply Prior.neutral (prior L ql ha F fl hi) px slack bd w pt ql (h₀.trans_le (hQ.trans ql.le))
    fl sg ct pr m ch.measurable
  intro Λ pl
  obtain ⟨w,u₀,init,g⟩ := r L ql F fl hi Λ pl
  exact ⟨w,u₀,init,fun de b => g de b h⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
