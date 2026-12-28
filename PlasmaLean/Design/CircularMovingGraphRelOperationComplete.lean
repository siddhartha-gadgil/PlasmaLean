/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOperationCertified
public import PlasmaLean.Design.CircularMovingGraphRelEveryTrace

/-! # A common SI operating bound on the complete pulse family -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse Pulse.Spatial Cuts

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {P₀ R N Q L ε Λ : ℝ} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ} {s : Sensors} {u : ℝ → Space → Cell}

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₀ C₁ : ℝ}

namespace CompleteRun

/-- A single ceiling is fixed before choosing the dilation, the complete pulse
and the measurement domains. The representatives are obtained from the physical
pulse before comparing with either homogeneous cell. -/
theorem operation (b : LaunchCap.Bounds v H C₀)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (mh : Measurable H) (pl : Q < L) (h : ∀ i, Measurable (rate i))
    (sg : ∀ d, Sample.Singular d rate) (P : Parameters) (N : ℝ)
    (pm : 0 ≤ P.A+10*N) (he : 0 < ε) (hc : P.c = c) (hq : P.q = 0.01)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9) :
    ∃ B : ℝ, ∀ᶠ Λ : ℝ in atTop, ∀ {P₀ R tol : ℝ} {s : Sensors}
      (r : CompleteRun v H x y (chargeUnit ε) 10 (by norm_num) P P₀ R N Q L s rate Λ tol),
      ∃ u : ℝ → Space → Cell,
        Every.Traces a.p P masses (charges (chargeUnit ε)) rate 10 L (Λ*R+10) (P.A+10*N)
          r.g (r.run 0).w (r.run 0).u₀ (H ∘ Dilation.back Λ) r.J u ∧
        ∀ I O W : Set Space, ∀ R₀ : ℝ,
          Operation.Local u x y (Dilation.back Λ ⁻¹' I) (Dilation.back Λ ⁻¹' O) R₀ →
          ∃ σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W),
            r.Certified W u σ ∧
            (Operation.input σ a.p P u).Valid x y (Dilation.back (SI.light*Λ) ⁻¹' I)
              (Dilation.back (SI.light*Λ) ⁻¹' O) (SI.light*R₀) B ε := by
  obtain ⟨K₀,_,observations⟩ := observed b wall mh pl h (sg L) P N (chargeUnit ε)
  obtain ⟨G,D,_,_,pd,representatives⟩ := Spatial.profiles a.p P L pm
  refine ⟨Operation.ceiling P (P.A+10*N) G K₀ (chargeUnit ε) D,?_⟩
  filter_upwards [observations] with Λ observedΛ P₀ R tol s r
  have m : Measurable (H ∘ Dilation.back Λ) :=
    mh.comp (show Measurable (Dilation.back Λ) by unfold Dilation.back; fun_prop)
  have i : IntegrableOn (H ∘ Dilation.back Λ) (ball 0 (Λ*R+10+1)) :=
    IntegrableOn.of_bound measure_ball_lt_top m.aestronglyMeasurable C₀
      (ae_of_all _ (fun _ => b.incident _))
  obtain ⟨u,p⟩ := r.whole.every (by norm_num) pm m i masses_pos h (sg L)
  obtain ⟨f⟩ := representatives p
  refine ⟨u,p,?_⟩
  intro I O W R₀ hl
  obtain ⟨o,ho⟩ := observedΛ r (Dilation.back (SI.light*Λ) ⁻¹' W)
  refine ⟨system o f pd (sg D) p,r.certify p o ho f pd (sg D),?_⟩
  have g := r.system_gauss p pm (sg L) he o ho f pd (sg D)
  have k := Operation.valid (Spatial.thermal o f pd (sg D) p) hc hq
    (Operation.cells_of_traces pm p) (slot_R o f pd (sg D) p) (slot_M o f pd (sg D) p) hl g
  rwa [scale_preimage,scale_preimage] at k

end CompleteRun

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
