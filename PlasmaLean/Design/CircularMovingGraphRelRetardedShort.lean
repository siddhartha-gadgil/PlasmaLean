/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedLifetime
public import PlasmaLean.Design.CircularMovingGraphRelGlobalEnergyFixed
public import PlasmaLean.Design.CircularMovingGraphRelRetardedCoilEnergy
public import PlasmaLean.Design.CircularMovingGraphRelBackgroundScaled

/-! # Local weak solutions on the actual scaled winding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₀ C₁ : ℝ}

/-- Unregularized trajectories with the prescribed six-species launch on
every sufficiently large device. The duration may depend on the momentum
cap, and precedes both the device size and the outer sensor radius. -/
def ShortBurn (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space) (e T : ℝ) : Prop :=
  ∃ (P : Parameters) (P₀ R N Q : ℝ), P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧
    0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧ ∃ d : 0 ≤ P.A+T*N,
    ∀ L > Q, ∀ rate : Fin 6 → ℝ → ℝ, (∀ i, Measurable (rate i)) →
      (∀ i, ContinuousOn (rate i) (Ioi 0)) → (∀ i, ∀ v > 0, 0 ≤ rate i v) →
      Sample.Singular L rate → ∃ S ∈ Ioc 0 T, ∀ᶠ Λ : ℝ in atTop,
      ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      let s := Sensors.radial _ d F hi
      ∃ w U g J, Initialized v H x y e 1 P.A P₀ R Λ w U ∧
        GlobalDynamics s a.p P masses (charges e) rate S L (Λ*R+S) g w U
          (H ∘ Dilation.back Λ) J ∧
        WholePulse a.p P masses (charges e) rate S L (Λ*R+S) (P.A+T*N) g w U
          (H ∘ Dilation.back Λ) J ∧
        GlobalEnergy s a.p P S L g w U J ∧
        RawEnergy a.p P S L g w U J ∧
        CoilEnergy a.p P S L g w U (H ∘ Dilation.back Λ) J ∧
        ∀ᵐ t ∂volume.restrict (Ioc 0 S), ∀ᵐ z : Space,
          let u := Transport.stateAt L g t z
          (∀ᵐ y ∂Species.μ, s.law a.p P u y = Rel.Transfer.rawLaw a.p P u y) ∧
            localLoss s a.p P u = Rel.Transfer.rawLoss a.p P u

theorem ControlledBurn.short (b : ControlledBurn x y v H e T p) (pt : 0 < T)
    (w : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (bd : LaunchCap.Bounds v H C₀) (m : MemLp H 2 volume) (hH : Measurable H) :
    ShortBurn x y v H e T := by
  obtain ⟨P,P₀,R,N,Q,hc,hq,hp,h0,hr,hn,hQ,d,r⟩ := b.stopped pt
  refine ⟨P,P₀,R,N,Q,hc,hq,hp,h0,hr,hn,hQ,d,?_⟩
  intro L pl rate h ct pr sg
  obtain ⟨B,S,_,ps,st,life⟩ := StoppedRun.lifetime bd w pt pl h sg P N e
  refine ⟨S,⟨ps,st⟩,?_⟩
  filter_upwards [life,eventually_gt_atTop (0:ℝ),coil_clearance v S] with Λ span pΛ clear F l hi s
  let ε (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have pe (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have ph (n : ℕ) : ε n ≤ 1 := by
    unfold ε
    rw [div_le_iff₀ (by positivity),one_mul]
    exact le_add_of_nonneg_left (by positivity)
  have thin : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let k (n : ℕ) := MaxwellGroup.Kernel.regularizer (pe n)
  have unit (n : ℕ) : (k n).UnitAt (ε n) := MaxwellGroup.Kernel.regularizer_unit _
  obtain ⟨run⟩ := r L pl F l hi (fun _ => Λ) (fun _ => pΛ) k rate h ε pe
  have reach (t : ℝ) (ht : t < S) : ∀ᶠ n in atTop, t ≤ (run n).time :=
    Eventually.of_forall fun n => ht.le.trans (span (unit n) (pe n) (run n)).1
  have cs : Measurable (H ∘ Dilation.back Λ) :=
    hH.comp (show Measurable (Dilation.back Λ) from
      ((continuous_const (y:=Λ⁻¹)).smul (continuous_id (X:=Space))).measurable)
  obtain ⟨Y,z,g,J,sample,law,energy⟩ := StoppedRun.global_energy_solution (RelBackground.scaled_mem pΛ m)
    cs thin bd run (fun n => (common_launch (P := P) (run n).initial (run 0).initial).1)
    unit ph ct pr pe (lt_of_le_of_lt (h0.le.trans hQ) pl) ps reach sg thin
  have raw := sample.raw_energy law energy ps.le l
  have total := raw.complete (RelBackground.scaled_mem pΛ m)
    (fun _ ht => w.coil_change _ run sample law pe pΛ clear ht)
  exact ⟨(run 0).w,(run 0).u₀,g,J,(run 0).initial,law,law.whole l,energy,
    raw,total,law.dynamics.raw l⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
