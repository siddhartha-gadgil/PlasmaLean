/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoilRealization
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Approximating a source layer by a meridian and shrinking loops -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl

open Set Filter Topology MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Pass to the quotient by the closed span. A layer of responses which vanish
in that quotient has zero integral there as well. -/
theorem layer_approx {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {d : Y → H}
    {A : Set (Source H)} {h h₀ : H}
    (meridian : h₀ ∈ Submodule.span ℝ (incident A))
    (repr : h = h₀ + ∫ y, d y ∂μ)
    (dip : ∀ᵐ y ∂μ, d y ∈ closure (Submodule.span ℝ (incident A) : Set H)) :
    h ∈ closure (Submodule.span ℝ (incident A) : Set H) := by
  let L := Submodule.span ℝ (incident A)
  let W := L.topologicalClosure
  let : IsClosed (W : Set H) := L.isClosed_topologicalClosure
  rw [repr, ← L.topologicalClosure_coe]
  apply W.add_mem (L.le_topologicalClosure meridian)
  by_cases hd : Integrable d μ
  · apply (Submodule.Quotient.mk_eq_zero W).mp
    change W.mkQL (∫ y, d y ∂μ) = 0
    rw [← W.mkQL.integral_comp_comm hd]
    have eq : (fun y => W.mkQL (d y)) =ᵐ[μ] fun _ => 0 := by
      filter_upwards [dip] with y hy
      apply (Submodule.Quotient.mk_eq_zero W).mpr
      change d y ∈ (L.topologicalClosure : Set H)
      rwa [L.topologicalClosure_coe]
    rw [integral_congr_ae eq, integral_zero]
  rw [integral_undef hd]
  exact W.zero_mem

variable {Z ι : Type*} [TopologicalSpace Z] [MeasurableSpace Z] {k : Z → H} {z : Z}
    {l : Filter ι}

/-- Normalized averages converge for any shrinking family, including disks
whose supports lie in a plane in three-space. -/
theorem shrinking_average (ν : ι → Measure Z) [∀ i, IsProbabilityMeasure (ν i)]
    (ck : ContinuousAt k z) (integ : ∀ᶠ i in l, Integrable k (ν i))
    (shrink : ∀ s ∈ 𝓝 z, ∀ᶠ i in l, ∀ᵐ x ∂ν i, x ∈ s) :
    Tendsto (fun i => ∫ x, k x ∂ν i) l (𝓝 (k z)) := by
  rw [Metric.tendsto_nhds]
  intro ε pe
  have near : {x | dist (k x) (k z) < ε/2} ∈ 𝓝 z :=
    ck (Metric.ball_mem_nhds _ (half_pos pe))
  filter_upwards [integ,shrink _ near] with i hi h
  have small : ∀ᵐ x ∂ν i, ‖k x - k z‖ ≤ ε/2 := by
    filter_upwards [h] with x hx
    rw [← dist_eq_norm]
    exact le_of_lt hx
  have bound := norm_integral_le_of_norm_le_const small
  rw [integral_sub hi (integrable_const _), integral_const] at bound
  simpa [dist_eq_norm] using bound.trans_lt (by simpa using half_lt_self pe :
    ε/2 * (ν i).real univ < ε)

theorem dipole_approx {A : Set (Source H)} [l.NeBot]
    (ν : ι → Measure Z) [∀ i, IsProbabilityMeasure (ν i)]
    (ck : ContinuousAt k z) (integ : ∀ᶠ i in l, Integrable k (ν i))
    (shrink : ∀ s ∈ 𝓝 z, ∀ᶠ i in l, ∀ᵐ x ∂ν i, x ∈ s)
    (loops : ∀ᶠ i in l, (∫ x, k x ∂ν i) ∈ Submodule.span ℝ (incident A)) :
    k z ∈ closure (Submodule.span ℝ (incident A) : Set H) :=
  mem_closure_of_tendsto (shrinking_average ν ck integ shrink) loops

end PlasmaLean.Circular.CoilControl
