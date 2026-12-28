/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityBudgeted

/-! # Deposition reserve and control-volume transport on the same physical device -/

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


open Cuts PhaseData

/-- The threshold θ is fixed before the launch. The power and gain
conclusions are unconditional throughout the perturbation class.
The smallest cuts use the local protection hypothesis in `Budgeted`. -/
def Controlled (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space) (W : Set Space) (ε θ : ℝ) (ha : a.Sharp) : Prop :=
  let e := Spatial.chargeUnit ε
  ∃ B, Regular B ∧ closure B ⊆ core v.R v.z ∧ ∃ d₀ D₀ : ℝ, 0 < d₀ ∧ d₀ < D₀ ∧
  ∃ (P : Parameters) (P₀ R N Q : ℝ), Mild.Column.Shared x y P.A P₀ ∧
    P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧ 0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
    ∃ d : 0 ≤ P.A+10*N, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ᶠ L : ℝ in atTop, Q < L ∧ ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
    ∃ D K M F₀ : ℝ, 0 ≤ D ∧ 0 ≤ K ∧ 0 ≤ M ∧ ∀ η : ℝ, 0 < η →
    ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ᶠ Λ : ℝ in atTop,
      Nonempty (Survey v W B d₀ D₀ Λ) ∧ ∃ w u₀, Initialized v H x y e 1 P.A P₀ R Λ w u₀ ∧
      ∀ {amp : ℝ} {w' : Total}, amp ∈ Icc (0:ℝ) σ → Stability.Neutral (charges e) amp w w' →
      ∃ u : CompleteRun v H x y e 10 (by norm_num) P P₀ R N Q L
          (Sensors.radial _ d F hi) (fun i s => α i/s^3) Λ amp,
        (∀ n, (u.run n).w = w') ∧ Pair u (D*amp^2) ∧
        (∃ f, Traced u f) ∧ ∀ f, Traced u f → Both u f (K*Λ^3*amp^2+M*Λ^2) ∧
          (∀ t ∈ Icc (0:ℝ) 10, |released v Λ a.p P f t - target v x y t| < η) ∧
          Every.EnergyBalance a.p P f (u.run 0).w (u.run 0).u₀ (H ∘ Dilation.back Λ) u.J ∧
          rel amp (pulseVolume v) (electrons f Λ) ∧ rel amp (referenceHeat v x y) (heat f Λ) ∧
          Absorbed Λ f (released v Λ a.p P f 10) ∧
          ∃ σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W), Instrumented u W f σ F₀ ∧
          ∀ q : Survey v W B d₀ D₀ Λ, ∀ p : Burn.Operating.Plant, p.Safe →
          ∃ l, Logged q σ a.p P f ε amp p l ∧ Budgeted q θ u ha l



theorem Metered.controlled {ε θ : ℝ} (j : Metered x y v H W ε)
    (inner : (core v.R v.z).Nonempty) (ha : a.Sharp)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (ch : Continuous H) (fit : Fits v θ) :
    Controlled x y v H W ε θ ha := by
  obtain ⟨B,m,inside,d₀,D₀,pd,h,P,P₀,R,N,Q,c,hc,hq,hp,h₀,hr,hn,hQ,d,r⟩ := j
  refine ⟨B,m,inside,d₀,D₀,pd,h,P,P₀,R,N,Q,c,hc,hq,hp,h₀,hr,hn,hQ,d,?_⟩
  intro α pos
  filter_upwards [r α pos] with L hL
  obtain ⟨ql,hL⟩ := hL
  refine ⟨ql,?_⟩
  intro F fl hi
  obtain ⟨D,K,M,F₀,pD,pK,pM,g⟩ := hL F fl hi
  refine ⟨D,K,M,F₀,pD,pK,pM,?_⟩
  intro η pe
  obtain ⟨σ,pσ,hσ⟩ := g η pe
  obtain ⟨δ,pδ,b⟩ := budget inner (Sensors.radial _ d F hi) a P fit.1.1
  obtain ⟨σ',pσ',hσ'⟩ := small_radius inner x y L K M pδ
  have scale : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop Spatial.light_pos
  refine ⟨min σ σ',⟨lt_min pσ.1 pσ',(min_le_left ..).trans pσ.2⟩,?_⟩
  filter_upwards [hσ,hσ',eventually_gt_atTop 0,scale.eventually (eventually_ge_atTop 1),
    clear_buffer m inside] with Λ hΛ hδ pl p clear
  obtain ⟨q,w,u₀,init,r⟩ := hΛ
  refine ⟨q,w,u₀,init,?_⟩
  intro amp w' h₁ hw
  obtain ⟨u,l,pair,t,k⟩ := r ⟨h₁.1,h₁.2.trans (min_le_left ..)⟩ hw
  refine ⟨u,l,pair,t,?_⟩
  intro f tr
  obtain ⟨est,err,energy,count,heat,gain,σ,j,k⟩ := k f tr
  refine ⟨est,err,energy,count,heat,gain,σ,j,?_⟩
  intro q w safe
  obtain ⟨l,record⟩ := k q w safe
  have sm := est.small tr pl q (hδ amp ⟨h₁.1,h₁.2.trans (min_le_right ..)⟩)
  have cfg : Settings (Sensors.radial _ d F hi) P P.A P₀ L P.c :=
    ⟨rfl,hq,hQ.trans ql.le,le_add_of_nonneg_right (mul_nonneg (by norm_num) hn),le_rfl,rfl,
      fun z hz => Transfer.Window.outer_plateau _ d F z
        ((mem_closedBall_zero_iff.mp hz).trans fl)⟩
  rw [hc] at cfg
  exact ⟨l,record,sm.budgeted b cfg c le_rfl d tr record.toObserved j.thermal ha wall ch
    (cube_rates pos rfl L).2.2 pl p fit clear⟩

end Stability

/-- The full perturbation class meets the two instantaneous rate
requirements, keeps a strict deposited-energy reserve on every prefix
and the inventory thresholds above any preassigned small fraction.
The subclass fixed on the past of that fraction has all-cut transport. -/
theorem ten_second_neutral_transport (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ d : Device τ b, d.TenSeconds ∧ ∀ η : ℝ, 0 < η →
      ∃ θ ∈ Ioc (0:ℝ) η, Stability.Fits d.v θ ∧
      ∀ {c : ℝ} (x : Rel.Kernel.Zone d.a c 1) (y : Rel.Kernel.Zone d.a c 0.9)
        (ε : ℝ), 0 < ε → Stability.Controlled x y d.v d.H d.W ε θ d.sharp := by
  obtain ⟨d,h,j⟩ := ten_second_neutral_records τ b pt pb
  obtain ⟨z,hz⟩ := d.inhabited
  have m : (PhaseData.core d.v.R d.v.z).Nonempty :=
    ⟨z,d.pair.inside (subset_closure (d.pair.nest (subset_closure hz)))⟩
  refine ⟨d,h,?_⟩
  intro η p
  obtain ⟨θ,l,f⟩ := Stability.fits_small m p
  exact ⟨θ,l,f,fun {_} x y ε he => (j x y ε he).controlled m d.sharp d.wall d.field_continuous f⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
