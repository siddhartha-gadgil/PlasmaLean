/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.DriftVariation
public import PlasmaLean.Theory.Circular.DriftFlow
public import PlasmaLean.Theory.Circular.PhaseSlope
public import PlasmaLean.Theory.Circular.ActionPulse

/-! # Confinement throughout each phase cycle up to the inverse-square horizon -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular
open Set Real Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Launch parameters of the nth cycle. The drift scale and energy remain fixed. -/
def cycleStart (f : ℝ × ℝ × E → ℝ → E) (p : ℝ × ℝ × E) (n : ℕ) : ℝ × ℝ × E :=
  (p.1,p.2.1,(fun z => f (p.1,p.2.1,z) (2*π))^[n] p.2.2)

/-- A statement on every full arc, including both mirrors. -/
def ArcHorizon (H : ℝ × ℝ × ℝ × E → E) (a : ℝ) (f : ℝ × ℝ × E → ℝ → E) : Prop :=
  ∀ U ∈ 𝓝 ((0:ℝ),a,(0:E)), ∃ T : ℝ, 0 < T ∧
    ∀ᶠ p in 𝓝 ((0:ℝ),a,(0:E)), ∀ n : ℕ, (n:ℝ)*p.1^2 ≤ T →
      let q := cycleStart f p n
      f q 0 = q.2.2 ∧ ∀ u ∈ Icc 0 (2*π),
        (p.1,p.2.1,f q u) ∈ U ∧ HasDerivAt (f q) (p.1 • H (u,p.1,p.2.1,f q u)) u

omit [FiniteDimensional ℝ E] in
/-- Return confinement and small single arcs imply confinement for every phase. -/
theorem arc_horizon {H : ℝ × ℝ × ℝ × E → E} {a : ℝ} {f : ℝ × ℝ × E → ℝ → E}
    (h : ReturnHorizon (fun p => f p (2*π)) a)
    (sol : ∀ᶠ p in 𝓝 ((0:ℝ),a,(0:E)), f p 0 = p.2.2 ∧
      ∀ u ∈ Icc 0 (2*π), HasDerivAt (f p) (p.1 • H (u,p.1,p.2.1,f p u)) u)
    (small : ∀ V ∈ 𝓝 (0:E), ∀ᶠ p in 𝓝 ((0:ℝ),a,(0:E)), ∀ u ∈ Icc 0 (2*π), f p u ∈ V) :
    ArcHorizon H a f := by
  intro U hU
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨s,hs,ok⟩ := Metric.mem_nhds_iff.mp ((sol.and
    (small _ (Metric.ball_mem_nhds _ hr))).and (Metric.ball_mem_nhds ((0:ℝ),a,(0:E)) hr))
  obtain ⟨T,ht,steps⟩ := h _ (Metric.ball_mem_nhds _ hs)
  refine ⟨T,ht,?_⟩
  filter_upwards [steps,Metric.ball_mem_nhds ((0:ℝ),a,(0:E)) hs] with p step hp n hn
  let q := cycleStart f p n
  have hq : q ∈ Metric.ball ((0:ℝ),a,(0:E)) s := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hp
    exact ⟨hp.1,step n hn⟩
  obtain ⟨⟨⟨init,ds⟩,b⟩,near⟩ := ok hq
  refine ⟨init,fun u hu => ⟨sub ?_,ds u hu⟩⟩
  simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at near ⊢
  exact ⟨near.1,near.2.1,b u hu⟩

/-- Existence, tangency and confinement for the two-label phase system. -/
theorem phase_confinement {B : ℝ × ℝ × (ℝ × ℝ) → ℝ}
    {Q : ℝ × ℝ × (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ} {ρ : ℝ × ℝ → ℝ}
    {J : ℝ × (ℝ × ℝ) → ℝ} {a κ m : ℝ} {c : ℝ → ℝ × ℝ}
    (cb : ∀ u ∈ Icc 0 (2*π), ∀ n : ℕ, ContDiffAt ℝ n B (u,a,0))
    (cq : ∀ u ∈ Icc 0 (2*π), ∀ n : ℕ, ContDiffAt ℝ n Q (u,a,0))
    (act : ∀ᶠ x in 𝓝 (a,(0:ℝ × ℝ)), (∫ u in 0..2*π, B (u,x)) = κ * J x)
    (per : ∀ᶠ x in 𝓝 (a,(0:ℝ × ℝ)), Q (0,x) = Q (2*π,x)) (hk : κ ≠ 0)
    (cr : ∀ n : ℕ, ContDiffAt ℝ n ρ 0) (hr : ρ 0 ≠ 0)
    (peak : PeakFamily J a c m) (cj : ContDiffAt ℝ 2 J (a,0)) :
    ∃ f : ℝ × ℝ × (ℝ × ℝ) → ℝ → ℝ × ℝ,
      TangentReturn J a (fun p => f p (2*π)) ∧
      (∀ᶠ x in 𝓝 (a,(0:ℝ × ℝ)), let D := fderiv ℝ (fun y => J (x.1,y)) x.2
        fderiv ℝ (fun p => f p (2*π)) (0,x) (1,0) =
          ((ρ x.2)⁻¹ * (κ * D (0,1)), (ρ x.2)⁻¹ * -(κ * D (1,0)))) ∧
      ReturnHorizon (fun p => f p (2*π)) a ∧ ArcHorizon (phaseSlope B Q ρ) a f := by
  have sm := phaseSlope_smooth cb cq cr hr
  obtain ⟨f,cf,sol,small,joint⟩ := drift_flow sm
  have v := drift_variation sm cf sol joint
  have tr : TangentReturn J a (fun p => f p (2*π)) := by
    refine ⟨cf,v.mono (fun _ h => h.1),?_⟩
    filter_upwards [v,phaseSlope_tangent cb cq act per hk cr hr] with x hx tx
    rw [hx.2]
    exact tx
  have horizon := peak.horizon cj tr
  refine ⟨f,tr,?_,horizon,arc_horizon horizon sol small⟩
  filter_upwards [v,phaseSlope_average cb cq act per hk cr hr] with x hx tx
  exact hx.2.trans tx

end PlasmaLean.Circular
