/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoCrop

/-! # Removing the fixed-width errors in the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

open Translate
variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {α η N : ℝ}
    {χ W : ℝ → Y → ℝ} {K : Set Y}

variable {R U A J B : ℝ} {φ : ℝ × ℝ → ℝ} {ρ : Space → ℝ}

def rawD (i : Fin 6) (W : ℝ → Y → ℝ) (y : Front.Phase) :=
  |phaseOf (speciesPhase r i) y - phaseOf W y|

theorem test_left (i : Fin 6) (p : 0 < B) (u : 0 < U) (wide : 2*U < R)
    (cp : ContDiff ℝ 1 φ) (cm : ContDiff ℝ 1 ρ)
    (op : ∀ t ∈ Icc 0 T, ∀ z, B < |z| → φ (t,z) = 0)
    (c : Probe T K (tensor (cropped B φ) (capped U ρ)))
    (w : ContDiff ℝ 1 (Function.uncurry W))
    (zero : ∀ t ∈ Icc 0 T, ∀ x : Y, U ≤ ‖x.2‖ → speciesPhase r i t x = W t x) :
    let F := Front.integrand i (field r i) (rawD r i W) φ ρ
    Integrable F (Front.region T R) ∧ (∫ y, F y ∂Front.region T R) =
      ∫ t in Ioc 0 T, ∫ x, lhsRaw (tensor (cropped B φ) (capped U ρ))
        W (speciesPhase r i) (speciesFlow r i) t x := by
  intro F
  let ψ := tensor (cropped B φ) (capped U ρ)
  let f := lhsRaw ψ W (speciesPhase r i) (speciesFlow r i)
  have g := left_conf c w (confined_phase r i) (confined_flow r i)
  have j : Integrable (phaseOf f) (Front.region T R) ∧
      (∫ y, phaseOf f y ∂Front.region T R) = ∫ t in Ioc 0 T, ∫ x, f t x := by
    refine reorder c.compact g (fun t x l => by simp [f,ψ,lhsRaw,acting,c.zero t x l]) ?_
    intro t x hx
    have l := wide.trans_le (not_lt.mp (mt mem_ball_zero_iff.mpr hx))
    have j : capped U ρ =ᶠ[𝓝 x.2] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds l)] with y hy
      simp [capped,Radial.zero u (t:=‖y‖) (by rw [abs_norm]; exact le_of_lt hy)]
    unfold f lhsRaw ψ acting
    rw [tensor_action (cropped_smooth B cp) (capped_smooth u cm),j.fderiv_eq,j.eq_of_nhds]
    simp
  have e : phaseOf f =ᵐ[Front.region T R] F := by
    unfold Front.region
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Line.slab_interior T)] with y hy
    have hp : cropped B φ =ᶠ[𝓝 y.1] φ :=
      (continuous_fst.continuousAt.eventually (Ioo_mem_nhds hy.1 hy.2)).mono
        (fun z hz => cropped_eq p op z (Ioo_subset_Icc_self hz))
    by_cases l : ‖y.2‖ < U
    · have hm : capped U ρ =ᶠ[𝓝 y.2] ρ := by
        filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds l)] with x hx
        simp [capped,Radial.one u (t:=‖x‖) (by rw [abs_norm]; exact le_of_lt hx)]
      unfold phaseOf f lhsRaw ψ acting
      rw [tensor_action (cropped_smooth B cp) (capped_smooth u cm),hp.fderiv_eq,
        hm.fderiv_eq,hp.eq_of_nhds,hm.eq_of_nhds,mul_neg]
      rfl
    have k := zero _ (Ioo_subset_Icc_self hy) (y.1.2,y.2) (not_lt.mp l)
    simp [F,Front.integrand,rawD,phaseOf,f,lhsRaw,k]
  exact ⟨j.1.congr e,(integral_congr_ae e.symm).trans j.2⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
