/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityDensityPlateau

/-! # Preassignment with a nonzero density perturbation even at the centre -/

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

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}


/-- All perturbations meeting the neutral amplitude bound are
allowed outside one specified ball. Inside the ball the density can
change by any common fractional decrement in the same interval. -/
def Central (e amp : ℝ) (b : Space) (w w' : Total) : Prop :=
  Neutral (charges e) amp w w' ∧
  ∃ δ ∈ Icc (0:ℝ) amp, ∀ᵐ z ∂ν, z.1 ∈ ball b 12 → w' z = (1-δ)*w z

/-- The plan is independent of the decrement and of the remaining
launch, the regularization sequence, time, species and plant. Every
permitted amplitude admits the explicit spatially uniform relative
depletion of all initial particles. -/
def Centered (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space) (W : Set Space) (ε : ℝ) (ha : a.Sharp) : Prop :=
  let e := Spatial.chargeUnit ε
  ∃ B, Regular B ∧ closure B ⊆ core v.R v.z ∧ ∃ d₀ D₀ : ℝ, 0 < d₀ ∧ d₀ < D₀ ∧
  ∃ (P : Parameters) (P₀ R N Q : ℝ), Mild.Column.Shared x y P.A P₀ ∧
    P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧ 0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
    ∃ d : 0 ≤ P.A+10*N, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ᶠ L : ℝ in atTop, Q < L ∧ ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
    ∃ D K M F₀ : ℝ, 0 ≤ D ∧ 0 ≤ K ∧ 0 ≤ M ∧ ∀ η : ℝ, 0 < η →
    ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ A : ℝ, ∀ᶠ Λ : ℝ in atTop,
      (∃ q : Survey v W B d₀ D₀ Λ, q.Sweeps) ∧ ∃ w u₀, Initialized v H x y e 1 P.A P₀ R Λ w u₀ ∧
      ∀ q : Survey v W B d₀ D₀ Λ, q.Sweeps → A < volume.real (q.Z (resolutionCut Λ)) ∧
      ∃ (q' : Survey v W B d₀ D₀ Λ) (b : Space), Planned q q' b ∧
      ∀ amp ∈ Icc (0:ℝ) σ,
      (∃ w' : Total, Central e amp b w w' ∧ ∀ᵐ z ∂ν, w' z = (1-amp)*w z) ∧
      ∀ w' : Total, Central e amp b w w' →
      ∃ u : CompleteRun v H x y e 10 (by norm_num) P P₀ R N Q L
          (Sensors.radial _ d F hi) (fun i s => α i/s^3) Λ amp,
        (∀ n, (u.run n).w = w') ∧ Pair u (D*amp^2) ∧
        (∃ f, Traced u f) ∧ ∀ f, Traced u f → Both u f (K*Λ^3*amp^2+M*Λ^2) ∧
          (∀ t ∈ Icc (0:ℝ) 10, |released v Λ a.p P f t - target v x y t| < η) ∧
          Every.EnergyBalance a.p P f (u.run 0).w (u.run 0).u₀ (H ∘ Dilation.back Λ) u.J ∧
          rel amp (pulseVolume v) (electrons f Λ) ∧ rel amp (referenceHeat v x y) (heat f Λ) ∧
          Absorbed Λ f (released v Λ a.p P f 10) ∧
          ∃ σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W), Instrumented u W f σ F₀ ∧
          ∀ p : Burn.Operating.Plant, p.Safe →
          ∃ l, Logged q' σ a.p P f ε amp p l ∧ Successful q' x y ha l

theorem Preassigned.density {ha : a.Sharp} (h : Preassigned x y v H W ε ha)
    (inner : (core v.R v.z).Nonempty) : Centered x y v H W ε ha := by
  obtain ⟨B,m,inside,d₀,D₀,pd,h,P,P₀,R,N,Q,c,hc,hq,hp,h₀,hr,hn,hQ,d,r⟩ := h
  refine ⟨B,m,inside,d₀,D₀,pd,h,P,P₀,R,N,Q,c,hc,hq,hp,h₀,hr,hn,hQ,d,?_⟩
  intro α pos
  filter_upwards [r α pos] with L hL
  obtain ⟨ql,hL⟩ := hL
  refine ⟨ql,?_⟩
  intro F fl hi
  obtain ⟨D,K,M,F₀,pD,pK,pM,g⟩ := hL F fl hi
  have cfg : Settings (Sensors.radial _ d F hi) P P.A Q L P.c :=
    ⟨rfl,hq,ql.le,le_add_of_nonneg_right (mul_nonneg (by norm_num) hn),le_rfl,rfl,
      fun z hz => Transfer.Window.outer_plateau _ d F z
        ((mem_closedBall_zero_iff.mp hz).trans fl)⟩
  rw [hc] at cfg
  refine ⟨D,K,M,F₀,pD,pK,pM,?_⟩
  intro η pe
  obtain ⟨σ,pσ,hσ⟩ := g η pe
  have scale : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop Spatial.light_pos
  refine ⟨σ,pσ,?_⟩
  intro A
  filter_upwards [hσ A,clear_buffer m inside,fits_resolution inner,
    scale.eventually (eventually_ge_atTop 1)] with Λ hΛ clear fit pl
  obtain ⟨sw,w,u₀,init,k⟩ := hΛ
  refine ⟨sw,w,u₀,init,?_⟩
  intro q hq
  obtain ⟨size,q',b,plan,t⟩ := k q hq
  have a := q.buffer pl fit plan.inside
  rw [← CompleteRun.scale_preimage,mem_preimage,Dilation.back,inv_smul_smul₀
    Spatial.light_pos.ne'] at a
  obtain ⟨hit,i,_⟩ := clear _ a
  refine ⟨size,q',b,plan,?_⟩
  intro amp h
  constructor
  · obtain ⟨w',n,h'⟩ := multiplier (β:=fun _ => 1-amp) (δ:=amp)
      measurable_const (fun _ => by rw [show 1-amp-1 = -amp by ring,abs_neg,abs_of_nonneg h.1])
      init.1.1.neutral
    exact ⟨w',⟨n,amp,⟨h.1,le_rfl⟩,h'.mono fun _ e _ => e⟩,h'⟩
  rintro w' ⟨n,δ,j,m⟩
  obtain ⟨_,u,l,pair,f,y⟩ := t h n
  refine ⟨u,l,pair,f,?_⟩
  have p : 1-δ ∈ Icc (0.9:ℝ) 1 := by
    constructor <;> linarith only [j.1,j.2,h.2,pσ.2]
  have pat := plateau_of_density p init c hQ cfg le_rfl (u.run 0).source hit i m
  intro f tr
  obtain ⟨est,err,energy,count,heat,gain,σ,j,k⟩ := y f tr
  refine ⟨est,err,energy,count,heat,gain,σ,j,?_⟩
  intro plant safe
  obtain ⟨l,record,success⟩ := k plant safe
  exact ⟨l,record,success pat⟩

end Stability

theorem ten_second_neutral_centered (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ d : Device τ b, d.TenSeconds ∧
      ∀ {c : ℝ} (x : Rel.Kernel.Zone d.a c 1) (y : Rel.Kernel.Zone d.a c 0.9)
        (ε : ℝ), 0 < ε → Stability.Centered x y d.v d.H d.W ε d.sharp := by
  obtain ⟨d,h,j⟩ := ten_second_neutral_preassigned τ b pt pb
  obtain ⟨z,hz⟩ := d.inhabited
  have m : (PhaseData.core d.v.R d.v.z).Nonempty :=
    ⟨z,d.pair.inside (subset_closure (d.pair.nest (subset_closure hz)))⟩
  exact ⟨d,h,fun {_} x y ε he => (j x y ε he).density m⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
