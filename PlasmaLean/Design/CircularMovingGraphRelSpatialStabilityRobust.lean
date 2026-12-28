/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityAbsorbed
public import PlasmaLean.Design.CircularMovingGraphRelEveryEnergyRun

/-! # Ten-second event gain with measured launch readings -/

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


open PhaseData

/-- The radius is uniform in the spatial scale, after choosing
the event-yield tolerance. Both gain ratios concern the actual
nonlinear history, as do the two closed-time energy balances. -/
def Robust (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space) (e : ℝ) : Prop :=
  ∃ (P : Parameters) (P₀ R N Q : ℝ), Mild.Column.Shared x y P.A P₀ ∧
    P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧ 0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
    ∃ d : 0 ≤ P.A+10*N, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ᶠ L : ℝ in atTop, Q < L ∧ ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
    ∃ D K M : ℝ, 0 ≤ D ∧ 0 ≤ K ∧ 0 ≤ M ∧ ∀ η : ℝ, 0 < η →
    ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ᶠ Λ : ℝ in atTop,
      ∃ w u₀, Initialized v H x y e 1 P.A P₀ R Λ w u₀ ∧
      ∀ {amp : ℝ} {w' : Total}, amp ∈ Icc (0:ℝ) σ → Stability.Neutral (charges e) amp w w' →
      ∃ u : CompleteRun v H x y e 10 (by norm_num) P P₀ R N Q L
          (Sensors.radial _ d F hi) (fun i s => α i/s^3) Λ amp,
        (∀ n, (u.run n).w = w') ∧ Pair u (D*amp^2) ∧
        (∃ f, Traced u f) ∧ ∀ f, Traced u f → Both u f (K*Λ^3*amp^2+M*Λ^2) ∧
          (∀ t ∈ Icc (0:ℝ) 10, |released v Λ a.p P f t - target v x y t| < η) ∧
          Every.EnergyBalance a.p P f (u.run 0).w (u.run 0).u₀ (H ∘ Dilation.back Λ) u.J ∧
          rel amp (pulseVolume v) (electrons f Λ) ∧ rel amp (referenceHeat v x y) (heat f Λ) ∧
          Absorbed Λ f (released v Λ a.p P f 10)

theorem robust (inner : (core v.R v.z).Nonempty) (ch : Continuous H)
    (b : Fusing x y v H e) : Robust x y v H e := by
  obtain ⟨P,P₀,R,N,Q,h,hc,hq,hp,h₀,hr,hn,hQ,d,r⟩ := b
  refine ⟨P,P₀,R,N,Q,h,hc,hq,hp,h₀,hr,hn,hQ,d,?_⟩
  intro α pos
  filter_upwards [r α pos] with L hL
  obtain ⟨ql,hL⟩ := hL
  refine ⟨ql,?_⟩
  intro F fl hi
  have s₀ : Settings (Sensors.radial _ d F hi) P P.A P₀ L c :=
    ⟨hc,hq,hQ.trans ql.le,le_add_of_nonneg_right (mul_nonneg (by norm_num) hn),le_rfl,rfl,
      fun z hz => Transfer.Window.outer_plateau _ d F z
        ((mem_closedBall_zero_iff.mp hz).trans fl)⟩
  obtain ⟨D,K,M,pD,pK,pM,g⟩ := hL F fl hi
  refine ⟨D,K,M,pD,pK,pM,?_⟩
  intro η pe
  obtain ⟨σ,pσ,hσ⟩ := g η pe
  refine ⟨min σ 0.001,⟨lt_min pσ.1 (by norm_num),min_le_right ..⟩,?_⟩
  filter_upwards [hσ,eventually_gt_atTop 0] with Λ hΛ pl
  obtain ⟨w,u₀,init,r⟩ := hΛ
  refine ⟨w,u₀,init,?_⟩
  intro amp w' ha hw
  obtain ⟨u,l,pair,t,b⟩ := r ⟨ha.1,ha.2.trans (min_le_left ..)⟩ hw
  refine ⟨u,l,pair,t,?_⟩
  intro f tr
  obtain ⟨est,err,yield⟩ := b f tr
  obtain ⟨ce,he⟩ := startup s₀ h pl tr
  exact ⟨est,err,u.energy_balance tr ch (cube_rates pos rfl L).2.2,ce,he,
    yield.absorbed inner s₀ h pl tr ⟨ha.1,ha.2.trans (min_le_right ..)⟩⟩

end Stability

open Rel.Kernel PhaseData

/-- The same device admits the measured operating family and a full
relative neutral ball with closed-time phase, field and event-yield
control. The enlarged family uses measured launch counts and heat.
The operating family's auxiliary plant clauses are separate. -/
theorem ten_second_neutral_gain (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ d : Device τ b, d.TenSeconds ∧
      ∀ {c : ℝ} (x : Zone d.a c 1) (y : Zone d.a c 0.9) (e : ℝ),
        Stability.Robust x y d.v d.H e := by
  obtain ⟨d,h,g⟩ := ten_second_fusing τ b pt pb
  obtain ⟨z,hz⟩ := d.inhabited
  have m : (core d.v.R d.v.z).Nonempty :=
    ⟨z,d.pair.inside (subset_closure (d.pair.nest (subset_closure hz)))⟩
  exact ⟨d,h,fun {_} x y e => Stability.robust m d.field_continuous (g x y e)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
