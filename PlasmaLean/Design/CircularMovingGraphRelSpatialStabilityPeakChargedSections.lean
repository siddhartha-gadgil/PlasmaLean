/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakCharged

/-! # Joint continuity using only charged angular diffusion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Sections

variable {T t u h b M Z z : ℝ}


open PlanarResponse.Opening

variable {τ β c ε P₀ R₀ N Q L C Λ tol : ℝ}
    {w : Device τ β} {X : Rel.Kernel.Zone w.a c 1} {Y : Rel.Kernel.Zone w.a c 0.9}
    {par : Parameters} {s : Sensors} {angle : Fin 6 → ℝ → ℝ}
    {W : Set Space}
    {r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol}

open Spatial

open Transit.Heat Transit.Heat.Signed
variable {α : Fin 6 → ℝ} {δ : ℝ}

theorem continuous_of_charged (v : FlowData r.cells α)
    (he : 0 < ε) (pl : 0 < Λ) (pα : ∀ i, i ≠ 5 → 0 < α i) : ContinuousSections r := by
  have j (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 10) :=
    amperes_integrable r he pl (Ioc_subset_Icc_self ht)
  have u (δ : ℝ) (p : 0 < δ) : Approximable (window δ) (smoothRead (amperes r)) :=
    rescale light_pos (charged_approximation v he pl pα p)
  refine ⟨sharp_continuous j u,?_,fun t ht => sharp_ae (j t ht) (u _ ht.1) ht.2⟩
  intro t ht z
  have h := trace_limit (j t ht) (u _ ht.1) ht.2 z
  rw [instantCurrent,h.limUnder_eq]
  exact h

/-- A single scale threshold for every run, including perturbed releases.
No geometric condition on tangency to the observed plane is needed for
existence of the trace. -/
theorem charged_sections
    (bounds : ∃ C₀, LaunchCap.Bounds w.v w.H C₀)
    (he : 0 < ε) (pM : 0 ≤ par.A + 10*N) (pl : Q < L) (pos : ∀ i, 0 ≤ α i)
    (pα : ∀ i, i ≠ 5 → 0 < α i) :
    ∀ᶠ Λ : ℝ in atTop,
      ∀ {c : ℝ} {X : Rel.Kernel.Zone w.a c 1} {Y : Rel.Kernel.Zone w.a c 0.9}
        {P₀ R₀ C tol : ℝ} {s : Sensors} {W : Set Space}
        (r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s
          (fun i s => α i / s^3) W C Λ tol), ContinuousSections r := by
  obtain ⟨C₀,bd⟩ := bounds
  have m (j : Fin 6) : Measurable (fun s => α j / s^3) := by fun_prop
  have sg := (SheetRun.cube_rates pos rfl L).2.2
  obtain ⟨B,_,bc⟩ := CompleteRun.field_ceiling bd w.wall (by norm_num : (0:ℝ) < 10)
    pl m sg par N (chargeUnit ε)
  obtain ⟨N₁,D₁,p₁,_,_,pv⟩ := Spatial.profiles w.a.p par L pM
  filter_upwards [bc,eventually_gt_atTop 0] with Λ b pΛ c X Y P₀ R₀ C tol s W r
  obtain ⟨v⟩ := pv r.traces
  have q : Continuous (w.H ∘ Dilation.back Λ) :=
    w.field_continuous.comp (by unfold Dilation.back; fun_prop)
  have i : IntegrableOn (w.H ∘ Dilation.back Λ) (ball 0 (Λ*R₀+10+1)) :=
    (q.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  refine continuous_of_charged ?_ he pΛ pα
  refine ⟨w.a.p,par,par.A+10*N,N₁,D₁,L,Λ*R₀+10,chargeUnit ε,
    ‖charges (chargeUnit ε)‖ * (B+B),r.run.g,(r.run.run 0).w,(r.run.run 0).u₀,
    w.H ∘ Dilation.back Λ,r.run.J,pM,p₁,r.run.whole,r.traces,v,q.measurable,i,m,sg,?_⟩
  intro j
  filter_upwards [b r.run univ] with t e
  exact acceleration (chargeUnit ε) j e


end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
