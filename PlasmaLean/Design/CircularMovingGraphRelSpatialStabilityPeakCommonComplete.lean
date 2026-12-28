/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakCommonPrior

/-! # A common radial observer before all zones and every bounded set of rates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift growth reach)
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


namespace Stability.Peak


open Rel.Kernel.Local.Reaction (commonParameters)

variable {C : ℝ} {pc : 0 ≤ C}

def KineticFamily (a : Rel.Kernel.Preparation) (pc : 0 ≤ C) (P₀ N : ℝ) :=
  ∀ {c : ℝ} (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9),
    Preset x y (commonParameters x.fit pc) P₀ N P₀

theorem KineticFamily.complete (common : KineticFamily a pc P₀ N)
    (b : ControlledBurn x y v H e 10 (by norm_num))
    (w : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (bd : LaunchCap.Bounds v H C₀) (m : MemLp H 2 volume) (ch : Continuous H)
    (far : Tendsto H (cocompact Space) (𝓝 0)) :
    ∃ R > 0, ∀ M₀ : ℝ,
    ∀ᶠ L : ℝ in atTop, P₀ < L ∧ ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
    ∀ {c : ℝ} (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9),
    let P := commonParameters x.fit pc
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, α i ≤ M₀) →
    ∃ σ ∈ Ioc (0:ℝ) 1, ∀ᶠ Λ : ℝ in atTop,
      ∃ w u₀, Initialized v H x y e 1 P.A P₀ R Λ w u₀ ∧
      ∀ {amp : ℝ} {w' : Total}, amp ∈ Icc (0:ℝ) σ → Stability.Neutral (charges e) amp w w' →
      ∃ u : CompleteRun v H x y e 10 (by norm_num) P P₀ R N P₀ L
          (Sensors.radial _ (common x y).radial F hi) (fun i s => α i/s^3) Λ amp, ∀ n, (u.run n).w = w' := by
  obtain ⟨R,hr,r⟩ := all_stopped b
  obtain ⟨_,_,D,_,_,_,_,trace⟩ := SheetRun.calibration w x y
  refine ⟨R,hr,?_⟩
  intro M₀
  let P := commonParameters x.fit pc
  let q := common x y
  let U := Column.referenceCap e P.A P₀ D 10 P
  let A := max 1 (max P₀ U)
  have qa : P₀ ≤ A := (le_max_left ..).trans (le_max_right ..)
  have ac : U ≤ A := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨X,px,prior⟩ := StoppedRun.common_prior a bd w (by norm_num : (0:ℝ) < 10) le_rfl m ch far M₀ pc
    trace q.hQ q.hn (le_max_left ..) qa ac q.radial R
  filter_upwards [eventually_ge_atTop A,eventually_gt_atTop P₀,
    eventually_gt_atTop (P₀+10*(‖charges e‖ * X))] with L ha ql slack
  refine ⟨ql,?_⟩
  intro F fl hi c x y P α pos ceil
  have q := common x y
  let rate (i : Fin 6) (v : ℝ) := α i / v^3
  have h (i) : Measurable (rate i) := by unfold rate; fun_prop
  obtain ⟨ct,pr,sg⟩ := SheetRun.cube_rates pos (show rate = _ from rfl) L
  apply Prior.neutral (prior L ql ha F fl hi q.shared pos ceil rfl h) px slack bd w (by norm_num) ql (q.launch.trans_le (q.hQ.trans ql.le))
    fl sg ct pr m ch.measurable
  intro Λ pl
  obtain ⟨w,u₀,init,g⟩ := r q L ql F fl hi Λ pl
  exact ⟨w,u₀,init,fun de b => g de b h⟩

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
