/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumCompact

/-! # Uniform positivity with bounded dipole rates and arbitrary other rates -/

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

open Sensor
variable {a : Spectrum} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
    {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}


theorem compact_rates (R : ℝ) (α : ℕ → Fin 6 → ℝ) (e : ℕ → Space)
    (p : ∀ n i, 0 ≤ α n i)
    (l : ∀ n, α n 0 ≤ R) (r : ∀ n, α n 2 ≤ R) (u : ∀ n, ‖e n‖ = 1) :
    ∃ A B, 0 ≤ A ∧ 0 ≤ B ∧ ∃ E : Space, ‖E‖ = 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => α (φ n) 0) atTop (𝓝 A) ∧ Tendsto (fun n => α (φ n) 2) atTop (𝓝 B) ∧
      Tendsto (fun n => e (φ n)) atTop (𝓝 E) := by
  let D := (Icc (0:ℝ) R ×ˢ Icc (0:ℝ) R) ×ˢ sphere (0:Space) 1
  have k : IsCompact D := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_sphere ..)
  have g : ∀ n, ((α n 0,α n 2),e n) ∈ D :=
    fun n => ⟨⟨⟨p _ _,l _⟩,⟨p _ _,r _⟩⟩,mem_sphere_zero_iff_norm.mpr (u _)⟩
  obtain ⟨⟨⟨A,B⟩,E⟩,⟨⟨h,j⟩,m⟩,φ,t,f⟩ := k.tendsto_subseq g
  exact ⟨A,B,h.1,j.1,E,mem_sphere_zero_iff_norm.mp m,φ,t,f.fst_nhds.fst_nhds,f.fst_nhds.snd_nhds,f.snd_nhds⟩

set_option maxHeartbeats 650000 in
theorem small_floor {β₀ : Fin 6 → ℝ}
    {d₀ : BalancedPulse b W S w Λ L F hi (fun i z => β₀ i/z^3)}
    (r₀ : Measurement d₀) (p₀ : ∀ i, 0 ≤ β₀ i) (R : ℝ) (o : 0 < δ) :
    ∃ σ ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → α 0 ≤ R → α 2 ≤ R →
    ∀ t ∈ Ioc (0:ℝ) σ, ∀ e : Space, ‖e‖ = 1 →
      σ ≤ ‖Sensor.probe (rim v w Λ δ) e (model d₀ α t)‖ := by
  by_contra! bad
  let v₀ (n : ℕ) := ((n:ℝ)+1)⁻¹
  have q : ∀ n, v₀ n ∈ Ioc (0:ℝ) 1 := fun n =>
    ⟨by unfold v₀; positivity,inv_le_one_of_one_le₀ (by norm_num)⟩
  have u : Tendsto v₀ atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  choose α hp hl hr t pt e he b using fun n => bad (v₀ n) (q n)
  have lt : Tendsto t atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
      (fun n => (pt n).1.le) (fun n => (pt n).2)
  let y := fun n => (t n)⁻¹
  have j : Tendsto y atTop atTop := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨lt,Eventually.of_forall fun n => (pt n).1⟩)
  obtain ⟨A,B,l,r,E,n,φ,i,l₁,r₁,e₁⟩ := compact_rates R α e hp hl hr he
  obtain ⟨a,ψ,m,k⟩ := extract R (y ∘ φ) (α ∘ φ) (fun n => inv_pos.mpr (pt (φ n)).1)
    (fun n => hp (φ n)) (fun n => hl (φ n)) (fun n => hr (φ n)) (j.comp i.tendsto_atTop)
  have z := k.model_limit d₀ (l₁.comp m.tendsto_atTop) (r₁.comp m.tendsto_atTop)
  have pos := norm_pos_iff.mpr (signal_ne k.fixed r₀ p₀ l r n o)
  have d := (directions (rim v w Λ δ) z (e₁.comp m.tendsto_atTop)).norm
  have s := u.comp (i.tendsto_atTop.comp m.tendsto_atTop)
  simp only [Function.comp_def,y,inv_inv] at d
  exact pos.not_ge (le_of_tendsto_of_tendsto' d s (fun n => (b (φ (ψ n))).le))

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
