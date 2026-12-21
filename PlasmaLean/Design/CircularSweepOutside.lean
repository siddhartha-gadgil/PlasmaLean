/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepExterior

/-! # Propagation of the exterior test around the whole swept torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c ω : ℝ} {S : Set Plane}
  {Y : ℝ → Plane} (d : SectionWitness F R z ι)

theorem sweep_outside {f : ℝ → ℝ} {r τ : ℝ} (h : IrrationalTorus p R z ι)
    (ext : Exterior d f r τ) (vac : VacuumField V B)
    (tr : ∀ t, Travels V B (2*π) (d.chart.C (Y t)))
    (ins : ∀ t, Y t ∈ band f r) (side : 0 < τ*((Y 0).2-f (Y 0).1))
    (tor : SweptTorus V B (d.chart.C ∘ Y) ω d.k)
    (apart : Disjoint (sweepRange B (d.chart.C ∘ Y) ω d.k) (range (torusMap R z))) :
    Disjoint (sweepRange B (d.chart.C ∘ Y) ω d.k) (closure (core R z)) := by
  let Z := d.chart.C ∘ Y
  let U := suspend (track B) Z (ω/(2*π))
  let K := torusMap (fun x t => 1+(U (d.k*t-x) t).1) (fun x t => (U (d.k*t-x) t).2)
  have ck : Continuous K := tor.2.2.2.2.2.1.continuous
  have path : IsPathConnected (range K) := by
    rw [← image_univ]
    exact isPathConnected_univ.image ck
  have z0 : K (0,0) = point (0,d.chart.C (Y 0)) := by
    have e := swept_zero (Z := Z) vac tr ω d.k 0
    rw [neg_zero] at e
    exact e
  exact outside_core (h.2.1 1 one_pos).isCompact_range_torusMap.isClosed path apart
    ⟨(0,0),z0⟩ (fun e => ext _ (ins 0) side (subset_closure e))

theorem exterior_shifts {Ω γ σ τ : ℝ} (sg : |σ| = 1) (st : |τ| = 1)
    (hi : ∃ᶠ ω in 𝓝[>] Ω, ω/(2*π) ∈ CoilControl.retained γ 6)
    (lo : ∃ᶠ ω in 𝓝[<] Ω, ω/(2*π) ∈ CoilControl.retained γ 6) :
    ∃ᶠ ω in 𝓝 Ω, 0 < τ*(σ*(ω-Ω)) ∧ ω/(2*π) ∈ CoilControl.retained γ 6 := by
  have nz : τ*σ ≠ 0 := abs_pos.mp (by rw [abs_mul,sg,st]; norm_num)
  intro bad
  rcases nz.lt_or_gt with neg|pos
  · apply lo
    filter_upwards [bad.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ω n lt
    exact fun m => n ⟨by rw [← mul_assoc]; exact mul_pos_of_neg_of_neg neg (sub_neg.mpr lt),m⟩
  · apply hi
    filter_upwards [bad.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ω n gt
    exact fun m => n ⟨by rw [← mul_assoc]; exact mul_pos pos (sub_pos.mpr gt),m⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
