/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepConstructionOuter

/-! # Recovery of the central rotation by continuity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem center_rotation {d : SectionWitness F R z ι} {V : Set Space} {B : Space → Space}
    {f : ℝ → ℝ} {H : ℝ ≃o ℝ} {Ω σ r : ℝ} (fl : PeriodFlanks d V B f H Ω σ r)
    (cf : Continuous f) (pr : 0 < r)
    (ct : ContinuousOn (lifted d (back B (2*π))) (band f r)) :
    ∀ t, lifted d (back B (2*π)) (H t,f (H t)) = (H (t+Ω),f (H (t+Ω))) := by
  obtain ⟨γ,D,_,_,right,_,get⟩ := fl
  let T := lifted d (back B (2*π))
  let Y := fun t => (H t,f (H t))
  have cy : Continuous Y := H.continuous.prodMk (cf.comp H.continuous)
  intro t
  change T (Y t) = Y (t+Ω)
  by_contra ne
  let ε := dist (T (Y t)) (Y (t+Ω)) / 3
  have pe : 0 < ε := div_pos (dist_pos.mpr ne) (by norm_num)
  have m : Y t ∈ band f r := by simp [Y,band,pr]
  have a : ContinuousAt T (Y t) := ct.continuousAt ((band_open cf r).mem_nhds m)
  obtain ⟨δ,pδ,bound⟩ := Metric.continuousAt_iff.mp a ε pe
  have cd : Continuous (fun ω : ℝ => D*|ω-Ω|) := by fun_prop
  have small : ∀ᶠ ω in 𝓝 Ω, D*|ω-Ω| < min δ ε :=
    cd.continuousAt.eventually (gt_mem_nhds (by simp [pe,pδ]))
  have close : ∀ᶠ ω in 𝓝 Ω, dist (Y (t+ω)) (Y (t+Ω)) < ε :=
    Metric.tendsto_nhds.mp ((cy.comp (continuous_const.add continuous_id)).tendsto Ω) ε pe
  have above : ∀ᶠ ω in 𝓝[>] Ω, Ω < ω := self_mem_nhdsWithin
  obtain ⟨ω,hω,gt,go,sm,near⟩ := (right.and_eventually
    (above.and ((get.and (small.and close)).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨Z,l,_⟩ := go (ne_of_gt gt) hω
  obtain ⟨_,_,_,step,distZ⟩ := l
  have b : dist (T (Z t)) (T (Y t)) < ε :=
    bound ((distZ t).1.trans_lt (lt_min_iff.mp sm).1)
  have c : dist (Z (t+ω)) (Y (t+ω)) < ε := (distZ _).1.trans_lt (lt_min_iff.mp sm).2
  rw [show T (Z t) = _ from step t,dist_comm] at b
  have smallD : dist (T (Y t)) (Y (t+Ω)) < ε + (ε+ε) :=
    (dist_triangle _ (Z (t+ω)) _).trans_lt (add_lt_add b
      ((dist_triangle _ (Y (t+ω)) _).trans_lt (add_lt_add c near)))
  unfold ε at smallD
  linarith

end PlasmaLean.Circular.Construction.Flow.Persist
