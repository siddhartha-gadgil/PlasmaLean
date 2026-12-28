/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityMasked

/-! # The single-ball class strictly contains the growing protected class -/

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


variable {w w' : Total} {u₀ : MaxwellGroup.State}

/-- Direct consequence of charge preservation and the measured
initial electron densities. It holds for every weak solution launched
from the new data, with all choices of the regularization sequence. -/
theorem beyond_guard (init : Initialized v H x y e 1 M P₀ R Λ w u₀)
    {η : ℝ} (sub : q.Z η ⊆ scaledInner v (SI.light*Λ))
    (sz : SI.light^3 * volume.real (ball (0:Space) 12) < volume.real (q.Z η))
    (p : 0 < δ) (b : Space) :
    ∃ w' : Total, Neutral (charges e) δ w w' ∧
      (∀ᵐ z ∂ν, z.1 ∈ ball b 12 → w' z = w z) ∧
      ∀ {P : Parameters} {N Q L : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ} {pt : (0:ℝ) ≤ 10}
        (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ δ),
        (∀ n, (r.run n).w = w') → ¬ Guard q η r := by
  obtain ⟨w',n,h,a⟩ := masked init p b
  refine ⟨w',n,h,?_⟩
  intro P N Q L s rate pt r l g
  have e := Spatial.light_pos
  have u : QuasiMeasurePreserving (Dilation.back SI.light) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero e.ne')
  have i : q.Z η ≤ᵐ[volume] Dilation.back SI.light ⁻¹' ball b 12 := by
    filter_upwards [u.ae a,u.ae (g.agree init l)] with z j k hz
    have s : SI.light • Dilation.back SI.light z ∈ q.Z η := by
      rwa [Dilation.back,smul_inv_smul₀ e.ne']
    have s' := sub hz
    unfold scaledInner at s'
    rw [← CompleteRun.scale_preimage] at s'
    exact j s' (k s)
  have f : volume (Dilation.back SI.light ⁻¹' ball b 12) ≠ ⊤ := by
    have a := (isBounded_ball (x:=b) (r:=(12:ℝ))).isCompact_closure
    exact (measure_lt_top_mono (preimage_mono subset_closure)
      (Dilation.scale_compact e a).measure_lt_top).ne
  have j := ENNReal.toReal_mono f (measure_mono_ae i)
  change volume.real (q.Z η) ≤ volume.real (Dilation.back SI.light ⁻¹' ball b 12) at j
  rw [Dilation.volume_scale e measurableSet_ball,Measure.addHaar_real_ball_center] at j
  exact sz.not_ge j

/-- The old test always implies the single-ball condition for the
same a priori choice of centre. -/
theorem Planned.contains {q' : Survey v W B d D Λ} (h : Planned q q' b)
    (g : Guard q (resolutionCut Λ) r) : Protected r b :=
  g b h.inside

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
