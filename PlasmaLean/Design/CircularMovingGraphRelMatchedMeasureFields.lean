/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureResponse

/-! # The magnetic and electric comparison reaches the terminal trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}
open Rel.Kernel.Local.Reaction
open Rel.Transfer.Sensors (shift)
open Flight MaxwellGroup RelJump
variable {P : Rel.Kernel.Local.Reaction.Parameters} {s : Rel.Transfer.Sensors}
  {P₀ R N Q A B δ : ℝ} {k : MaxwellGroup.Kernel}
  {pw : 0 < w} {pl : 0 < Λ} {p : 0 ≤ T}
  {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
  {V : ℝ → Cell}


variable (g : Benchmark v s P T L e Y V) (a : Profile J x e w Λ Rₘ C K D S)
variable (m : Solution v pw pl e T p P P₀ R N Q L s rate a.data.total T)
open Average (Spacetime)
open Pulse.Discrepancy
open LaunchCap


theorem observed_start (n : ℕ) :
    MaxwellGroup.extend (m.run n).pos.le (prefixHistory (m.run n).le (m.run n).u) 0 =
      field v pw pl := by
  unfold MaxwellGroup.extend
  rw [projIcc_of_mem _ (show (0:ℝ) ∈ Icc 0 (m.run n).time from ⟨le_rfl,(m.run n).pos.le⟩),
    (m.run n).pulse.evolution.field.equation]
  exact MaxwellGroup.initial ..

theorem Benchmark.field_bound (pr : 0 ≤ r) (size : r+T < J₀)
    (off : Clear v w Λ (J₀+1) b) {U : ℝ}
    (initial : phaseDistance 0 b J₀ a.data.total Y 0 ≤ U) :
    ∀ t ∈ Icc (0:ℝ) T,
      ‖localization b r (history a m t - field v pw pl)‖^2 ≤ g.factor * U := by
  have h : Continuous (history a m) := m.law.continuous
  have cl := isClosed_le (show Continuous (fun t =>
      ‖localization b r (history a m t - field v pw pl)‖^2) by fun_prop)
      (continuous_const (y:=g.factor * U))
  suffices sub : Ico (0:ℝ) T ⊆ {t |
      ‖localization b r (history a m t - field v pw pl)‖^2 ≤ g.factor * U} by
    have k := closure_minimal sub cl
    rw [closure_Ico m.positive.ne] at k
    exact fun _ h => k h
  intro t ht
  obtain ⟨Z,lim,est⟩ := g.approximations a m ht.1 ht.2 pr size (by simpa using off) initial
  obtain ⟨W,eq,a'⟩ := observed a m b r ht
  have i := ((a' t ⟨ht.1,le_rfl⟩).sub (a' 0 ⟨le_rfl,ht.1⟩)).norm.pow 2
  have f : history a m 0 = field v pw pl := MaxwellGroup.initial ..
  rw [f,← map_sub] at i
  refine le_of_tendsto_of_tendsto i (lim.comp m.sample.mono.tendsto_atTop) ?_
  filter_upwards [m.sample.mono.tendsto_atTop.eventually (est.and (m.reach t ht.2))] with n h
  have ht' : t ∈ Icc (0:ℝ) t := ⟨ht.1,le_rfl⟩
  refine le_trans (le_of_eq ?_) (h.1 t ht').2.1
  rw [← map_sub,local_norm,ballEnergy]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (eq n t),ae_restrict_of_ae (eq n 0),
    ae_restrict_of_ae (Lp.coeFn_sub (W n t) (W n 0))] with x et e₀ l
  have eq : MaxwellGroup.extend (m.run (m.z n)).pos.le
      (prefixHistory (m.run (m.z n)).le (m.run (m.z n)).u) t =
      (prefixHistory ht.2.le (m.run (m.z n)).u) (projIcc 0 t ht.1 t) := by
    unfold MaxwellGroup.extend
    rw [projIcc_of_mem _ (Icc_subset_Icc_right h.2 ht'),projIcc_of_mem _ ht']
    rfl
  rw [l,Pi.sub_apply,et,e₀,eq,observed_start a m,zero_add]

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
