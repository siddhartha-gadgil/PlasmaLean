/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStationaryObserved

/-! # Exact stationarity away from both pressure layers for the SI trajectory -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse Pulse.Spatial Cuts

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {P₀ R N Q L ε Λ : ℝ} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ} {s : Sensors} {u : ℝ → Space → Cell}

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₀ C₁ : ℝ}


namespace MeteredRun

variable {C : ℝ}

/-- At launch the datum is fixed on the whole space. Throughout the pulse
the same representative is used away from the fixed causal collar. -/
def Undisturbed (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) : Prop :=
  r.Canonical ∧ ∀ t ∈ Icc (0:ℝ) 10, ∀ z, z ∉ collar v (SI.light*Λ) (SI.light*23) →
    r.system.E t z = 0 ∧
    r.system.B t z = magneticUnit ε • v.field H (Dilation.back (SI.light*Λ) z)

/-- The original trajectory and simultaneous kinetic cells are retained.
The ceiling is chosen uniformly before the dilation and sensors. -/
theorem undisturbed_transfer (b : LaunchCap.Bounds v H C₀)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (mh : Measurable H) (pl : Q < L) (h : ∀ i, Measurable (rate i))
    (sg : ∀ d, Sample.Singular d rate) (P : Parameters) (N : ℝ)
    (pm : 0 ≤ P.A+10*N) (he : 0 < ε) (hc : P.c = c) (hq : P.q = 0.01)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9) :
    ∃ B : ℝ, ∀ᶠ Λ : ℝ in atTop, ∀ {P₀ R C tol : ℝ} {s : Sensors}
      (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol),
      ∃ z : MeteredRun v H x y ε P P₀ R N Q L s rate W B Λ tol,
        z.Undisturbed ∧ z.run = r.run ∧ z.cells = r.cells := by
  obtain ⟨K₀,_,observations⟩ := CompleteRun.observed b wall mh pl h (sg L) P N (chargeUnit ε)
  obtain ⟨G,D,_,_,pd,representatives⟩ := Spatial.profiles a.p P L pm
  refine ⟨Operation.ceiling P (P.A+10*N) G (max K₀ (‖readB‖ * C₀ + C₀)) (chargeUnit ε) D,?_⟩
  filter_upwards [observations,eventually_gt_atTop 0] with Λ observedΛ pos P₀ R C tol s r
  obtain ⟨f⟩ := representatives r.traces
  obtain ⟨d,hd⟩ := observedΛ r.run (Dilation.back (SI.light*Λ) ⁻¹' W)
  obtain ⟨o,ho,good⟩ := r.stationary_observation wall pos b mh d hd
  let σ := Spatial.system o f pd (sg D) r.traces
  have g := r.run.system_gauss r.traces pm (sg L) he o ho f pd (sg D)
  have k := Operation.valid (Spatial.thermal o f pd (sg D) r.traces) hc hq
    (Operation.cells_of_traces pm r.traces) (slot_R o f pd (sg D) r.traces)
    (slot_M o f pd (sg D) r.traces) r.clear g
  rw [CompleteRun.scale_preimage,CompleteRun.scale_preimage] at k
  refine ⟨⟨r.run,r.cells,r.traces,r.clear,σ,r.run.certify r.traces o ho f pd (sg D),k⟩,
    ⟨⟨?_,?_⟩,?_⟩,rfl,rfl⟩
  · change σ.E 0 = 0
    funext z
    rw [show σ.E 0 z = _ from system_E _ _ _ _ _ _ _,(good 0 _ (.inl rfl)).1,smul_zero]
    rfl
  · change σ.B 0 = _
    funext z
    rw [show σ.B 0 z = _ from system_B _ _ _ _ _ _ _,(good 0 _ (.inl rfl)).2,
      CompleteRun.scale_back]
    rfl
  intro t _ z hz
  rw [collar_scale] at hz
  obtain ⟨u,k⟩ := good t (Spatial.back z) (.inr hz)
  change σ.E t z = 0 ∧ σ.B t z = _
  simp only [σ,system_E,system_B,u,k,smul_zero,CompleteRun.scale_back,and_self]

end MeteredRun

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
