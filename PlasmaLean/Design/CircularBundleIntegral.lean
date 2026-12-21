/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBundleSmooth
public import PlasmaLean.Design.CircularBundleTaylor
public import PlasmaLean.Design.CircularBundleAverage

/-! # Exact spatial jets of the inverse-radius disk mean -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Metric
open scoped ContDiff

variable {R ρ : ℝ} {K : Set Space} {g : DiskPoint → Space → Space}

private theorem disk_weighted (h : ρ < R)
    (hg : ∀ p ∈ closedBall (0 : DiskPoint) ρ, ∀ x ∈ K, ContDiffAt ℝ ∞ (Function.uncurry g) (p,x))
    (x : Space) (hx : x ∈ K) (p : DiskPoint) (hp : p ∈ closedBall (0 : DiskPoint) ρ) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun (q : DiskPoint) y => (R + q 0)⁻¹ • g q y)) (p,x) := by
  have cf : ContDiff ℝ ∞ (fun q : DiskPoint × Space => R + q.1 0) := by fun_prop
  exact (cf.contDiffAt.inv (disk_radius_pos h hp).ne').smul (hg p hp x hx)

theorem disk_smooth (h : ρ < R)
    (hg : ∀ p ∈ closedBall (0 : DiskPoint) ρ, ∀ x ∈ K, ContDiffAt ℝ ∞ (Function.uncurry g) (p,x))
    (x : Space) (hx : x ∈ K) :
    ContDiffAt ℝ ∞ (fun y => diskMean R ρ (fun p => g p y)) x := by
  apply (contDiffAt_const (c := (diskMass R ρ)⁻¹)).smul
  exact contDiffAt_infty.mpr fun n => (disk_integral (disk_weighted h hg x hx) n).1

private theorem eval_mean {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (ev : E →L[ℝ] F) {G : DiskPoint → E} (h : ρ < R)
    (hg : ContinuousOn G (closedBall (0 : DiskPoint) ρ)) :
    ev (diskMean R ρ G) = diskMean R ρ (fun p => ev (G p)) := by
  unfold diskMean
  erw [map_smul, ← ev.integral_comp_comm (φ := fun p : DiskPoint => (R + p 0)⁻¹ • G p)
    (((disk_weight_cont h).smul hg).integrableOn_compact (isCompact_closedBall _ _))]
  simp

theorem disk_jet [CompactSpace ↥K] (h : ρ < R) (n : ℕ)
    (hg : ∀ p ∈ closedBall (0 : DiskPoint) ρ, ∀ x ∈ K, ContDiffAt ℝ ∞ (Function.uncurry g) (p,x)) :
    jet K n (fun x => diskMean R ρ (fun p => g p x)) =
      diskMean R ρ (fun p => jet K n (g p)) := by
  funext i
  apply ContinuousMap.ext
  intro x
  let ev : Jet K n →L[ℝ] (Space [×i.val]→L[ℝ] Space) :=
    (ContinuousMap.evalCLM ℝ x).comp (ContinuousLinearMap.proj i)
  change jet K n (fun y => diskMean R ρ (fun p => g p y)) i x = ev (diskMean R ρ (fun p => jet K n (g p)))
  rw [jet_apply (disk_smooth h hg),eval_mean (E := Jet K n) (G := fun p => jet K n (g p)) (F := Space [×i.val]→L[ℝ] Space) ev h (fun p hp => (jet_continuous n (hg p hp)).continuousWithinAt)]
  unfold diskMean
  erw [iteratedFDeriv_const_smul_apply (a := (diskMass R ρ)⁻¹) (i := i.val) (disk_integral (disk_weighted h hg x x.property) i.val).1,
    (disk_integral (disk_weighted h hg x x.property) i.val).2]
  congr 1
  apply setIntegral_congr_fun measurableSet_closedBall
  intro p hp
  have c : ∀ y ∈ K, ContDiffAt ℝ ∞ (g p) y :=
    fun y hy => (hg p hp y hy).comp y (contDiffAt_const.prodMk contDiffAt_id)
  change iteratedFDeriv ℝ i.val ((R + p 0)⁻¹ • g p) x =
    (R + p 0)⁻¹ • jet K n (g p) i x
  rw [iteratedFDeriv_const_smul_apply (a := (R + p 0)⁻¹) (i := i.val)
    ((c x x.property).of_le (by simp)),jet_apply c]

end PlasmaLean.Circular.CoilControl
