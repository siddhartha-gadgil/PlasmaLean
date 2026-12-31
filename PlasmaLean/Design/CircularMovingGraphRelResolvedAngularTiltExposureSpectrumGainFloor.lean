/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumGain

/-! # Uniform increments through a compact range of exposures -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure
namespace Spectrum

namespace Timing
open Onset.Relaxation Sensor
variable {α : Fin 6 → ℝ} {Y : ℝ → ℝ} {a c C r R σ η U E : ℝ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H} {G : ℝ}
  {d₀ : BalancedPulse b W S w Λ L F hi rate}
variable {j g : ℝ} {m : ℝ → ℝ}


variable {i : Fin 6}

theorem gain_floor (h : Polarized d₀ m C) (o : 0 < δ) (r : i = 0 ∨ i = 2)
    (k : 1 < a) (l : 0 ≤ U) :
    ∃ j > (0:ℝ), ∀ t ∈ Icc (0:ℝ) U, ∀ e : Space, ‖e‖ = 1 →
      j ≤ ‖Sensor.probe (rim v w Λ δ) e (gainAt d₀ i a t)‖ := by
  let K := Icc (0:ℝ) U ×ˢ sphere (0:Space) 1
  have c : IsCompact K := isCompact_Icc.prod (isCompact_sphere _ _)
  have b : K.Nonempty := ⟨(0,Layer.axis 0),⟨le_rfl,l⟩,
    mem_sphere_zero_iff_norm.mpr (Layer.unit_axis _)⟩
  have u : ContinuousOn (fun z : ℝ × Space => gainAt d₀ i a z.1) K :=
    (gain_cont d₀ i (zero_le_one.trans k.le)).comp continuous_fst.continuousOn
      (fun _ h => h.1.1)
  have f := (((probeFamily (rim v w Λ δ)).continuous.comp continuous_snd).continuousOn.clm_apply u).norm
  obtain ⟨⟨t,e⟩,⟨ht,he⟩,w⟩ := c.exists_isMinOn b f
  have x := mem_sphere_zero_iff_norm.mp he
  refine ⟨_,gain_positive (all_visible h o Subset.rfl x) r k ht.1,?_⟩
  intro s hs y n
  exact @w (s,y) ⟨hs,mem_sphere_zero_iff_norm.mpr n⟩

def Rise (d₀ : BalancedPulse b W S w Λ L F hi rate) (P : MaxwellGroup.State →L[ℝ] H)
    (a U j : ℝ) : Prop :=
  ∀ i, i = 0 ∨ i = 2 → ∀ t ∈ Icc (0:ℝ) U,
    j ≤ ‖P (gainAt d₀ i a t)‖

theorem common_rise (h : Polarized d₀ m C) (o : 0 < δ) (k : 1 < a) (l : 0 ≤ U) :
    ∃ j > (0:ℝ), Rise d₀ project a U j ∧
    ∀ D : Set Space, rim v w Λ δ ⊆ D → ∀ e : Space, ‖e‖ = 1 →
      Rise d₀ (Sensor.probe D e) a U j := by
  obtain ⟨j,p,f⟩ := gain_floor h o (.inl rfl) k l
  obtain ⟨j',p',g⟩ := gain_floor h o (.inr rfl) k l
  have q (D : Set Space) (s : rim v w Λ δ ⊆ D) (e : Space) (n : ‖e‖ = 1) :
      Rise d₀ (Sensor.probe D e) a U (min j j') := by
    intro i r t ht
    refine le_trans ?_ (probe_mono s e _)
    rcases r with rfl|rfl
    · exact (min_le_left ..).trans (f t ht e n)
    exact (min_le_right ..).trans (g t ht e n)
  refine ⟨_,lt_min p p',?_,q⟩
  intro i r t ht
  have b := q _ Subset.rfl _ (Layer.unit_axis 0) i r t ht
  rw [← probe_project] at b
  exact b.trans (contraction (probe_cap _ (Layer.unit_axis 0)) _)

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
