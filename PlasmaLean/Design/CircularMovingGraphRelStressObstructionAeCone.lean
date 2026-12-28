/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionAeGain

/-! # One scalar tolerance for a cone of boundary normals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {D O U W : Set Space} {z X : Space} {M h δ : ℝ} {g : Space → ℝ}

variable {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

/-- The cone and tolerance depend on the chosen momentum row but are
independent of the tangency location, the patch and the time window.
Each good patch would force a uniform positive signal at every small
scale, contradicting the normalized balance for almost every time. -/
theorem cone_test {E p : ℝ} (o : IsOpen W) (b : Balance W 10 M ρ S J)
    (hx : X ≠ 0) (pd : 0 < δ) (pe : 0 ≤ E) (pp : 0 < p) :
    ∃ (N : Set Space) (η : ℝ), IsOpen N ∧ X ∈ N ∧ 0 < η ∧ η ≤ p ∧
      ∀ Y ∈ N, ∀ O : Set Space, IsCompact O → ∀ z ∈ W,
      (∀ᵐ y ∂volume, ∀ᶠ h : ℝ in 𝓝[>] 0, z+h • y ∈ O ↔ ⟪Y,y⟫ ≤ 0) →
      ∀ U : Set Space, IsOpen U → z ∈ U →
      ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 10),
        ¬(∀ᵐ x ∂volume, x ∈ U →
          (x ∈ O → δ ≤ ⟪X,J t x⟫) ∧ (x ∉ O → ‖J t x‖ ≤ E*η)) := by
  obtain ⟨D,g,d,c,k,s,n,pg,side,gain⟩ := tangent_probe hx b.pos pd
  obtain ⟨R,_,r⟩ := loss_bound c k (δ/2) M
  let F := (∫ y in D, g y) * (δ/2)
  let H := ∫ y, ‖fderiv ℝ g y‖
  have a : 0 < F := mul_pos pg (half_pos pd)
  have h : 0 ≤ H := integral_nonneg fun _ => norm_nonneg _
  let η := min p ((F/4)/(1+H*E))
  have v : 0 < η := by unfold η; positivity
  have w : η * (1+H*E) ≤ F/4 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨N,f,i,l⟩ := nearby_normals k d hx side (show 0 < F/4 by positivity) R
  refine ⟨N,η,f,i,v,min_le_left _ _,?_⟩
  intro Y hy O co z zo tan U u zu
  apply no_uniform_signal (half_pos a) o zo b c k s n
  obtain ⟨r',pr,j⟩ := Metric.isOpen_iff.mp (o.inter u) z ⟨zo,zu⟩
  filter_upwards [l Y hy O co z tan,eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds pr)] with h q p e t ht g'
  obtain ⟨A,m,sub,x,y⟩ := q
  refine normalized_gain o b d c k s n p ((ball_subset_ball e.le).trans j)
    pe v.le pd r gain m sub y ?_ ht g'
  change F/2 + H*(E*η) + volume.real A * R ≤ F
  linarith only [w,v,x]

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
