/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSolution
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyHighNear

/-! # Uniform short-pulse existence from the smooth device launch -/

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

/-- One positive physical duration works across all the prepared profiles,
all sufficiently thick launch layers, and all admissible corrections.
For fixed interaction parameters, no regularization remains in the weak law. -/
theorem Family.short (pt : 0 < T) (ql : b.Q < L)
    {α : Fin 6 → ℝ} (ha : ∀ i, 0 ≤ α i) :
    ∃ σ ∈ Ioc (0 : ℝ) T, ∀ w, b.w₀ ≤ w → ∀ᶠ Λ : ℝ in atTop,
      ∃ pw : 0 < w, ∃ pl : 0 < Λ, ∀ F, L ≤ F → ∀ hi : Rel.Collision.A+7000 ≤ F,
      ∀ S, Correction J (w/Λ) K₀ S →
      Nonempty (Profile J x e w Λ b.Rₘ b.C b.K b.D S) ∧
      ∀ a : Profile J x e w Λ b.Rₘ b.C b.K b.D S,
      Nonempty (Solution v pw pl e T pt.le b.P b.P₀ b.R b.N b.Q L
        (Sensors.radial _ b.box F hi) (fun i t => α i/t^3) a.data.total σ) := by
  let rate (i : Fin 6) (t : ℝ) := α i/t^3
  have h (i : Fin 6) : Measurable (rate i) := by unfold rate; fun_prop
  obtain ⟨ct,pr,sg⟩ := SheetRun.cube_rates ha (show rate = _ from rfl) L
  obtain ⟨_,bd⟩ := v.cap
  obtain ⟨_,σ,_,ps,st,life⟩ := lifetime bd pt ql h sg b.P b.N e
  obtain ⟨_,_,_,_,_,p₀,_,pq,_⟩ := b.compatible
  have l := lt_trans (lt_of_lt_of_le p₀ pq) ql
  let ε (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have pe (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have ph (n : ℕ) : ε n ≤ 1 := by
    unfold ε
    rw [div_le_iff₀ (by positivity),one_mul]
    exact le_add_of_nonneg_left (by positivity)
  have thin : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let k (n : ℕ) := MaxwellGroup.Kernel.regularizer (pe n)
  have unit (n : ℕ) : (k n).UnitAt (ε n) := MaxwellGroup.Kernel.regularizer_unit _
  refine ⟨σ,⟨ps,st⟩,?_⟩
  intro w hw
  have pw := b.positive.2.2.2.2.1.trans_le hw
  filter_upwards [b.profile w hw,life,clearance v pw ps.le] with Λ hv span clear
  refine ⟨pw,hv.1,?_⟩
  intro F fl hi S hs
  refine ⟨hv.2.2 S hs,?_⟩
  intro a
  obtain ⟨r⟩ := Classical.nonempty_pi.mpr
    (fun n => b.run pt a hv.2.1 pw hv.1 ql fl hi (k n) h (pe n))
  exact Run.weak r unit ph pe thin ct pr sg l fl ps st
    (fun _ lt => Eventually.of_forall fun n =>
      lt.le.trans (span (unit n) (pe n) (r n)).1) (profile_vacant a) clear

/-- Nonvacuous example. Zero stress correction retains the smoothed
current. This example asserts no initial force cancellation. -/
theorem device_short (v : Device τ β) (x : Zone v.a c 1) (pe : 0 < ε)
    (pt : 0 < T) {α : Fin 6 → ℝ} (ha : ∀ i, 0 ≤ α i) :
    ∃ (u : Traces v) (J : Gaps u)
      (b : Family J x (Mild.Pulse.Spatial.chargeUnit ε) 0 T) (L F : ℝ)
      (hi : Rel.Collision.A+7000 ≤ F), b.Q < L ∧ L ≤ F ∧
    ∃ σ ∈ Ioc (0 : ℝ) T, ∀ w, b.w₀ ≤ w → ∀ᶠ Λ : ℝ in atTop,
      ∃ pw : 0 < w, ∃ pl : 0 < Λ,
      ∃ a : Profile J x (Mild.Pulse.Spatial.chargeUnit ε) w Λ b.Rₘ b.C b.K b.D 0,
      Nonempty (Solution v pw pl (Mild.Pulse.Spatial.chargeUnit ε)
        T pt.le b.P b.P₀ b.R b.N b.Q L (Sensors.radial _ b.box F hi)
        (fun i t => α i/t^3) a.data.total σ) := by
  obtain ⟨u,J,f⟩ := family v x pe pt
  obtain ⟨b⟩ := f 0 le_rfl
  let L := b.Q+1
  have ql : b.Q < L := lt_add_one _
  let F := max L (Rel.Collision.A+7000)
  have hi : Rel.Collision.A+7000 ≤ F := le_max_right _ _
  have fl : L ≤ F := le_max_left _ _
  obtain ⟨σ,ps,g⟩ := b.short pt ql ha
  refine ⟨u,J,b,L,F,hi,ql,fl,σ,ps,?_⟩
  intro w hw
  filter_upwards [g w hw] with Λ a
  obtain ⟨pw,pl,t⟩ := a
  obtain ⟨⟨a⟩,sol⟩ := t F fl hi 0 (Correction.zero J (div_pos pw pl).le le_rfl)
  exact ⟨pw,pl,a,sol a⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
