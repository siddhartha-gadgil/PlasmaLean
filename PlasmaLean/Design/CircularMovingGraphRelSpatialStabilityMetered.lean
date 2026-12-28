/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPlan

/-! # A uniform family of measured ten-second perturbations -/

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

/-- Device, zones, SI normalization and measurement geometry are
fixed independently of the perturbation. All traced solutions
carry measured gain records from their own physical SI system. -/
def Metered (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space) (W : Set Space) (ε : ℝ) : Prop :=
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
          ∃ l, Logged q σ a.p P f ε amp p l


theorem Robust.metered {C₀ ε : ℝ} (rob : Robust x y v H (Spatial.chargeUnit ε))
    (b : LaunchCap.Bounds v H C₀)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (ch : Continuous H) (he : 0 < ε) :
    Metered x y v H W ε := by
  obtain ⟨B,m,inside,d₀,D₀,pd,h,survey⟩ := surveys wall
  obtain ⟨P,P₀,R,N,Q,c,hc,hq,hp,h₀,hr,hn,hQ,d,r⟩ := rob
  refine ⟨B,m,inside,d₀,D₀,pd,h,P,P₀,R,N,Q,c,hc,hq,hp,h₀,hr,hn,hQ,d,?_⟩
  intro α pos
  filter_upwards [r α pos] with L hL
  obtain ⟨ql,hL⟩ := hL
  have rates : ∀ i, Measurable (fun t : ℝ => α i/t^3) := by intro i; fun_prop
  obtain ⟨F₀,inst⟩ := instruments b wall ch ql rates
    (fun d => (cube_rates pos rfl d).2.2) P N d he x y
  refine ⟨ql,?_⟩
  intro F fl hi
  obtain ⟨D,K,M,pD,pK,pM,g⟩ := hL F fl hi
  refine ⟨D,K,M,F₀,pD,pK,pM,?_⟩
  intro η pe
  obtain ⟨σ,pσ,hσ⟩ := g η pe
  refine ⟨σ,pσ,?_⟩
  filter_upwards [hσ,eventually_gt_atTop 0,survey,inst] with Λ hΛ pl q s
  obtain ⟨w,u₀,init,r⟩ := hΛ
  refine ⟨q,w,u₀,init,?_⟩
  intro amp w' ha hw
  obtain ⟨u,l,pair,t,b⟩ := r ha hw
  refine ⟨u,l,pair,t,?_⟩
  intro f tr
  obtain ⟨est,err,energy,count,heat,gain⟩ := b f tr
  obtain ⟨σ,j⟩ := s u tr
  refine ⟨est,err,energy,count,heat,gain,σ,j,?_⟩
  intro q w safe
  exact j.log q pl d tr gain (ha.2.trans (pσ.2.trans (by norm_num))) safe

end Stability

/-- The same device has its original operating family and a measured
neutral perturbation class. The latter's gain and balance statements
do not presuppose bounds on local thermal transport. -/
theorem ten_second_neutral_records (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ d : Device τ b, d.TenSeconds ∧
      ∀ {c : ℝ} (x : Rel.Kernel.Zone d.a c 1) (y : Rel.Kernel.Zone d.a c 0.9)
        (ε : ℝ), 0 < ε → Stability.Metered x y d.v d.H d.W ε := by
  obtain ⟨d,h,j⟩ := ten_second_neutral_gain τ b pt pb
  obtain ⟨_,k⟩ := d.cap
  exact ⟨d,h,fun {_} x y ε he => (j x y (Spatial.chargeUnit ε)).metered k d.wall
    d.field_continuous he⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
