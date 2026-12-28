/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityResponse

/-! # The limiting electromagnetic estimate on every closed time slice -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

/-- The cone estimate survives at the terminal time by strong
continuity of the actual Maxwell energy-space history. -/
theorem field_bound {Z : ℕ → ℝ} {B : ℝ} (lim : Tendsto Z atTop (𝓝 B))
    (est : ∀ᶠ n in atTop, Near 0 b d 10 pt Y (r.k n) (r.run n).u₀
      (r.run n).u (r.run n).f (Z n)) :
    ∀ t ∈ Icc (0:ℝ) 10, ‖localization b d (field r t - (r.run 0).u₀)‖^2 ≤ B := by
  have j : Continuous (field r) := r.law.continuous
  have cl := isClosed_le (show Continuous (fun t =>
      ‖localization b d (field r t - (r.run 0).u₀)‖^2) by fun_prop)
      (continuous_const (y:=B))
  suffices sub : Ico (0:ℝ) 10 ⊆ {t | ‖localization b d (field r t - (r.run 0).u₀)‖^2 ≤ B} by
    have k := closure_minimal sub cl
    rw [closure_Ico (by norm_num : (0:ℝ) ≠ 10)] at k
    exact fun _ h => k h
  intro t ht
  obtain ⟨W,e,a⟩ := observed r b d ht
  have i := ((a t ⟨ht.1,le_rfl⟩).sub (a 0 ⟨le_rfl,ht.1⟩)).norm.pow 2
  have f : field r 0 = (r.run 0).u₀ := MaxwellGroup.initial ..
  rw [f,← map_sub] at i
  refine le_of_tendsto_of_tendsto i (lim.comp r.sample.mono.tendsto_atTop) ?_
  filter_upwards [r.sample.mono.tendsto_atTop.eventually (est.and r.full)] with n h
  have ht' := Ico_subset_Icc_self ht
  refine le_trans (le_of_eq ?_) (h.1 t ht').2.1
  rw [← map_sub,local_norm,ballEnergy]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (e n t),ae_restrict_of_ae (e n 0),
    ae_restrict_of_ae (Lp.coeFn_sub (W n t) (W n 0))] with x et e₀ l
  have eq : MaxwellGroup.extend (r.run (r.z n)).pos.le
      (prefixHistory (r.run (r.z n)).le (r.run (r.z n)).u) t =
      (r.run (r.z n)).u (projIcc 0 10 pt t) := by
    unfold MaxwellGroup.extend
    rw [projIcc_of_mem _ (Icc_subset_Icc_right h.2.ge ht'),projIcc_of_mem _ ht']
    rfl
  rw [l,Pi.sub_apply,et,e₀,eq,StoppedRun.zero_state (Λ:=fun _ => Λ)
    (amp:=fun _ => tol) (δ:=r.ε) (k:=r.k) r.run,zero_add]

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
