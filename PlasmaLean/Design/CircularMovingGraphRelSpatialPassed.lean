/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialMeter
public import PlasmaLean.Design.CircularMovingGraphRelOperationComplete

/-! # Operational measurements of the same complete physical pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

/-- The geometry precedes the choice of run. Every completed run has
simultaneous SI representatives used by the entire test. -/
def Served (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (ε : ℝ) (P : Parameters) (P₀ R N Q L : ℝ) (s : Sensors)
    (rate : Fin 6 → ℝ → ℝ) (W B : Set Space) (lo hi C Λ : ℝ) : Prop :=
  0 < Λ ∧ ∃ p : PulsePlan x y (core v.R v.z) (core v.S v.w) W B lo hi C Λ,
    Nonempty (MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ) ∧
    Function.Surjective (fun r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ => r.run) ∧
    p.Serves (v := v) H ε P P₀ R N Q L s rate

/-- Common microscopic and operational parameters, including a single choice
of the normalized core buffer and the physical growth coefficients. -/
def OperatingPulse (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (ε : ℝ) (W : Set Space) : Prop :=
  ∃ B, Regular B ∧ closure B ⊆ core v.R v.z ∧ ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧
  ∃ (P : Parameters) (P₀ R N Q : ℝ), Column.Shared x y P.A P₀ ∧
    P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧ 0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
    ∃ d : 0 ≤ P.A+10*N, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ᶠ L : ℝ in atTop, Q < L ∧ ∃ C, ∀ F ≥ L, ∀ hF : Rel.Collision.A+7000 ≤ F,
    ∀ᶠ Λ : ℝ in atTop, Served v H x y ε P P₀ R N Q L
      (Sensors.radial _ d F hF) (fun i s => α i/s^3) W B lo hi C Λ

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₀ C₁ : ℝ}

theorem CompleteBurn.operating
    (b : CompleteBurn x y v H (Spatial.chargeUnit ε) 10 (by norm_num))
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (bd : LaunchCap.Bounds v H C₀) (mh : Measurable H) (he : 0 < ε)
    (k : SI.KineticTest x y (core v.R v.z) (core v.S v.w) W (SI.light*13))
    (micro : Microscopic v H x y (Spatial.chargeUnit ε)) :
    OperatingPulse v H x y ε W := by
  obtain ⟨B,reg,sub,lo,hi,plo,lhi,plans⟩ := pulse_plans k
  obtain ⟨P,P₀,R,N,Q,s,hc,hq,hp,h₀,hr,hn,hQ,d,r⟩ := b
  refine ⟨B,reg,sub,lo,hi,plo,lhi,P,P₀,R,N,Q,s,hc,hq,hp,h₀,hr,hn,hQ,d,?_⟩
  intro α pos
  let rate (i : Fin 6) (v : ℝ) := α i / v^3
  have h (i) : Measurable (rate i) := by unfold rate; fun_prop
  have sg (D : ℝ) := (SheetRun.cube_rates pos (show rate = _ from rfl) D).2.2
  filter_upwards [r α pos] with L aL
  obtain ⟨C,m⟩ := CompleteRun.operation bd wall mh aL.1 h sg P N d he hc hq x y
  refine ⟨aL.1,C,?_⟩
  intro F fl hF
  have u := micro P P₀ R N Q s hc hq hp h₀ hr hn hQ d α pos L aL.1 F fl hF
  filter_upwards [eventually_gt_atTop (0:ℝ),plans C,m,u,aL.2 F fl hF] with Λ pΛ kΛ mΛ uΛ rΛ
  obtain ⟨plan⟩ := kΛ
  let Z := MeteredRun v H x y ε P P₀ R N Q L (Sensors.radial _ d F hF) rate W C Λ
  have sur : Function.Surjective (fun j : Z => j.run) := by
    intro run
    obtain ⟨u,e,g⟩ := mΛ run
    have quiet := uΛ pΛ run u e
    obtain ⟨σ,cert,valid⟩ := g _ _ W 13 quiet
    exact ⟨⟨run,u,e,quiet,σ,cert,valid⟩,rfl⟩
  obtain ⟨run⟩ := rΛ
  obtain ⟨z,_⟩ := sur run
  exact ⟨pΛ,plan,⟨z⟩,sur,plan.serves⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
