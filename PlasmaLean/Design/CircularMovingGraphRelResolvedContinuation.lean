/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWidth
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSolution

/-! # Three-dimensional continuation through the prescribed interval -/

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

variable {τ β c ε T M R P₀ K₀ w Λ N Q L F δ C₀ : ℝ}
    {v : Device τ β} {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {P : Parameters} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {e : ℝ} {k : MaxwellGroup.Kernel} {f₀ : Total} {u₀ : MaxwellGroup.State}
variable {pw : 0 < w} {pl : 0 < Λ} {p : 0 ≤ T}
    {h : ∀ i, Measurable (rate i)}
variable {S : Space → Space →ₗ[ℝ] Space}
   {u : Mollifier.Traces v} {J : Mollifier.Gaps u} {Rₘ C K D : ℝ}

open Mollifier

variable (b : Family J x e K₀ T)
    {hi : Rel.Collision.A+7000 ≤ F}

/-- One weak solution from every admissible launch in this family. -/
def Family.Evolves (pt : 0 < T) (L F : ℝ) (hi : Rel.Collision.A+7000 ≤ F)
    (rate : Fin 6 → ℝ → ℝ) : Prop :=
  ∀ᶠ w in atTop, ∀ᶠ Λ in atTop,
    ∃ pw : 0 < w, ∃ pl : 0 < Λ,
    ∀ S, Correction J (w/Λ) K₀ S →
    Nonempty (Profile J x e w Λ b.Rₘ b.C b.K b.D S) ∧
    ∀ a : Profile J x e w Λ b.Rₘ b.C b.K b.D S,
      Nonempty (Solution v pw pl e T pt.le b.P b.P₀ b.R b.N b.Q L
        (Sensors.radial _ b.box F hi) rate a.data.total T)

/-- Reduction to the pointed initial data and spatially homogeneous
reference cells. The momentum radius precedes both length scales. -/
theorem Family.continuation (pt : 0 < T)
    {α : Fin 6 → ℝ} (ha : ∀ i, 0 ≤ α i) :
    ∃ L₀ > b.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      b.Limits L F hi → b.Evolves pt L F hi (fun i t => α i/t^3) := by
  let rate (i : Fin 6) (t : ℝ) := α i/t^3
  have h (i : Fin 6) : Measurable (rate i) := by unfold rate; fun_prop
  obtain ⟨_,bd⟩ := v.cap
  obtain ⟨_,_,_,_,_,_,_,hq,hc⟩ := b.compatible
  have pq : 1 ≤ b.Q :=
    (show (1:ℝ) ≤ 215000 by norm_num).trans ((le_max_left _ _).trans hc)
  obtain ⟨X,px,early⟩ := prior u bd pt pq hq ha (show rate = _ from rfl) h b.box e b.R
  let L₀ := b.Q + T*(‖charges e‖ * X) + 1
  have q₀ : b.Q < L₀ :=
    lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (lt_add_one _)
  refine ⟨L₀,q₀,?_⟩
  intro L l F fl hi cells
  have ql := q₀.trans_le l
  obtain ⟨ct,pr,sg⟩ := SheetRun.cube_rates ha (show rate = _ from rfl) L
  let ε (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have pe (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have ph (n : ℕ) : ε n ≤ 1 := by
    unfold ε
    rw [div_le_iff₀ (by positivity),one_mul]
    exact le_add_of_nonneg_left (by positivity)
  have thin : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let k (n : ℕ) := MaxwellGroup.Kernel.regularizer (pe n)
  have unit (n : ℕ) : (k n).UnitAt (ε n) := MaxwellGroup.Kernel.regularizer_unit _
  have span := b.span pt ql px ((lt_add_one _).trans_le l) bd sg (early L ql F hi)
    cells unit pe ph thin
  filter_upwards [span,eventually_ge_atTop b.w₀] with w sw hw
  have pw := b.positive.2.2.2.2.1.trans_le hw
  filter_upwards [b.profile w hw,sw,clearance v pw pt.le] with Λ hv pass clear
  refine ⟨pw,hv.1,?_⟩
  intro S hs
  refine ⟨hv.2.2 S hs,?_⟩
  intro a
  obtain ⟨r⟩ := Classical.nonempty_pi.mpr
    (fun n => b.run pt a hv.2.1 pw hv.1 ql fl hi (k n) h (pe n))
  exact Run.weak r unit ph pe thin ct pr sg ((zero_lt_one.trans_le pq).trans ql)
    fl pt le_rfl (fun _ lt => pass.mono fun n f =>
      lt.le.trans_eq (f pw hv.1 S hs a (r n)).symm) (profile_vacant a) clear

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
