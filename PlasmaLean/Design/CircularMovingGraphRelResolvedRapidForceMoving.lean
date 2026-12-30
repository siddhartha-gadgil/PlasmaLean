/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidForceSpatial

/-! # Rate-dependent strips for a time-dependent field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain

open Gross Gross.Tree Transition
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
namespace Magnetic.Rapid

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ r P V t L : ℝ} {s : Phase}

open Occupation.Variable

/-- First contacts from both signs, with births. The amplitude is at least
one. All kinetic inputs to the bound have physical spatial arguments. -/
theorem moving (k : Collar B) (c : ∀ x ∈ k.Ω, ContDiffAt ℝ 2 k.h x)
    (a : IsCompact (closure k.Ω)) (i : Fin 4) {P : ℝ} (p : 0 ≤ P) :
    ∃ L > (0:ℝ), Moving k i P L := by
  obtain ⟨m⟩ := mask_exists k a
  obtain ⟨C,b⟩ := field_bounds m c a
  refine ⟨constant C P i, lt_max_of_lt_left (one_pos.trans_le (constants b.positive p i).1), ?_⟩
  intro W D U y R ℓ t r reg u g l q v h j f d o
  obtain ⟨n,z⟩ := sized b p l q v h j
  have e : ∀ᵐ w ∂R, Cap k ℓ w P :=
    (throughout reg g (closed_zone k ℓ P) d o).mono fun _ w _ a => w a
  have h₁ := moving_detect b n g e u
  have sc := (strip_regular k (show 3*r < k.δ by linarith only [v,j]) ℓ).2
  have h₂ := localized_spatial reg (shell_meas k ℓ r) i g
    (wide_sensor m ℓ i t y c (one_pos.trans_le q)) (sq_pos_of_pos v) h₁
    (b₀:=1) (b₁:=0) (b₂:=0) (b₃:=(Real.sqrt t)⁻¹) (B:=B) (ℓ:=ℓ)
    (o.mono fun s d₀ => moving_cost b n c z (f s) d₀)
    (closed_mismatch reg (shell_closed k ℓ r) y i sc)
  simp only [one_mul,zero_mul,add_zero] at h₂
  exact h₂.trans (add_le_add (moving_entries b n g d) le_rfl)

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
