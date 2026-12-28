/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityMargin

/-! # Stable activated fusion on a single device -/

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

open PhaseData

/-- On every trace, every prefix of the normalized event yield is
arbitrarily close to the homogeneous target. At ten seconds even
the inflated preparation allowance clears the stated threshold. -/
def Fusing (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space) (e : ℝ) : Prop :=
  ∃ (P : Parameters) (P₀ R N Q : ℝ), Mild.Column.Shared x y P.A P₀ ∧
    P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧ 0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
    ∃ d : 0 ≤ P.A+10*N, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ᶠ L : ℝ in atTop, Q < L ∧ ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
    ∃ D K M : ℝ, 0 ≤ D ∧ 0 ≤ K ∧ 0 ≤ M ∧ ∀ η : ℝ, 0 < η →
    ∃ σ ∈ Ioc (0:ℝ) 1, ∀ᶠ Λ : ℝ in atTop,
      ∃ w u₀, Initialized v H x y e 1 P.A P₀ R Λ w u₀ ∧
      ∀ {amp : ℝ} {w' : Total}, amp ∈ Icc (0:ℝ) σ → Stability.Neutral (charges e) amp w w' →
      ∃ u : CompleteRun v H x y e 10 (by norm_num) P P₀ R N Q L
          (Sensors.radial _ d F hi) (fun i s => α i/s^3) Λ amp,
        (∀ n, (u.run n).w = w') ∧ Pair u (D*amp^2) ∧
        (∃ f, Traced u f) ∧ ∀ f, Traced u f → Both u f (K*Λ^3*amp^2+M*Λ^2) ∧
          (∀ t ∈ Icc (0:ℝ) 10, |released v Λ a.p P f t - target v x y t| < η) ∧
          Yield v Λ amp a.p P f

theorem fusing (inner : (core v.R v.z).Nonempty) (ch : Continuous H)
    (b : Averaged x y v H e) : Fusing x y v H e := by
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
  obtain ⟨D,K,M,pD,pK,pM,σ,pσ,hσ⟩ := hL F fl hi
  refine ⟨D,K,M,pD,pK,pM,?_⟩
  intro η pe
  obtain ⟨ρ,pρ,g⟩ := margin inner x y (eventFactor (Sensors.radial _ d F hi) a.p P L) K M pe
  refine ⟨min σ ρ,⟨lt_min pσ.1 pρ,(min_le_left ..).trans pσ.2⟩,?_⟩
  filter_upwards [hσ,g,eventually_gt_atTop 0] with Λ hΛ stable pl
  obtain ⟨w,u₀,init,r⟩ := hΛ
  refine ⟨w,u₀,init,?_⟩
  intro amp w' ha hw
  obtain ⟨u,l,pair,b⟩ := r ⟨ha.1,ha.2.trans (min_le_left ..)⟩ hw
  have sg := (cube_rates pos rfl L).2.2
  refine ⟨u,l,pair,traces u d ch sg,?_⟩
  intro f tr
  have a := b.both s₀ h d ch sg pl tr
  have e := a.release s₀ h le_rfl d pl tr
  obtain ⟨q,m⟩ := stable amp ⟨ha.1,ha.2.trans (min_le_right ..)⟩
  refine ⟨a,fun t ht => (e t ht).trans_lt q,?_⟩
  have p : 0 < preparation v amp :=
    mul_pos (by norm_num) (mul_pos (by linarith [ha.1]) (pulseVolume_pos inner))
  apply (lt_div_iff₀ p).mpr
  refine m.trans_le (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  linarith only [(abs_le.mp (e 10 (by norm_num))).1]

end Stability

open Rel.Kernel PhaseData

/-- The original measured device admits nonlinear perturbations with
a strong event-yield guarantee for the same ten-second pulse duration.
This ratio accounts only for the specified preparation allowance. -/
theorem ten_second_fusing (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ d : Device τ b, d.TenSeconds ∧
      ∀ {c : ℝ} (x : Zone d.a c 1) (y : Zone d.a c 0.9) (e : ℝ),
        Stability.Fusing x y d.v d.H e := by
  obtain ⟨d,h,g⟩ := ten_second_averaged τ b pt pb
  obtain ⟨z,hz⟩ := d.inhabited
  have m : (core d.v.R d.v.z).Nonempty :=
    ⟨z,d.pair.inside (subset_closure (d.pair.nest (subset_closure hz)))⟩
  exact ⟨d,h,fun {_} x y e => Stability.fusing m d.field_continuous (g x y e)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
