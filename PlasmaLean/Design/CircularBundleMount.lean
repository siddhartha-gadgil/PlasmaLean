/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBundleAverage
public import PlasmaLean.Design.CircularBundleTube
public import PlasmaLean.Design.CircularBundleSmooth
public import PlasmaLean.Design.CircularWireCircles
public import PlasmaLean.Design.CircularWireClearance

/-! # Meridional conductor disks in arbitrary orientations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

open Metric

structure Mount where
  y : Space
  u : Space
  v : Space
  R : ℝ
  pos : 0 < R
  hu : ‖u‖ = 1
  hv : ‖v‖ = 1
  ort : inner ℝ u v = 0

namespace Mount
variable (m : Mount) {K : Set Space} {ρ : ℝ}

def line := ringPath m.y m.u m.v m.R
def path := bundlePath m.y m.u m.v (cross m.u m.v) m.R
def field (μ : ℝ) := bundleField μ m.y m.u m.v (cross m.u m.v) m.R
def tube (ρ : ℝ) := cthickening ρ (range m.line)
def Clear (K : Set Space) (ρ : ℝ) := 0 < ρ ∧ ρ < m.R ∧ Disjoint (m.tube ρ) K

theorem inside {p : DiskPoint} (hp : p ∈ closedBall 0 ρ) (t : ℝ) :
    m.path p t ∈ m.tube ρ := by
  refine mem_cthickening_of_dist_le _ (m.line t) _ _ (mem_range_self _) ?_
  rw [path,line,bundle_near m.hu m.hv m.ort]
  simpa using mem_closedBall.mp hp

theorem valid (clear : m.Clear K ρ) {p : DiskPoint} (hp : p ∈ closedBall 0 ρ) :
    LoopOK K (m.path p) := by
  have ind : LinearIndependent ℝ ![m.u,m.v] := by
    apply Orthonormal.linearIndependent
    apply orthonormal_iff_ite.mpr
    have e := (real_inner_comm m.u m.v).trans m.ort
    intro i j
    fin_cases i <;> fin_cases j <;> simp [m.hu,m.hv,m.ort,e]
  have hr := disk_radius_pos clear.2.1 hp
  exact ⟨ring_smooth _ _ _ _, ring_periodic _ _ _ _,fun _ _ h => ring_injective hr ind h,
    fun t => Set.disjoint_left.mp clear.2.2 (m.inside hp t), ring_regular hr ind⟩

theorem smooth (μ : ℝ) (clear : m.Clear K ρ) (p : DiskPoint) (hp : p ∈ closedBall 0 ρ)
    (x : Space) (hx : x ∈ K) :
    ContDiffAt ℝ ∞ (Function.uncurry (m.field μ)) (p,x) :=
  bundle_smooth _ _ _ _ _ _ (fun t h => (m.valid clear hp).2.2.2.1 t ((show x = m.path p t from h) ▸ hx))

variable [CompactSpace ↥K]
def meanJet (K : Set Space) [CompactSpace ↥K] (n : ℕ) (μ ρ : ℝ) :=
  diskMean m.R ρ (fun p => jet K n (m.field μ p))

theorem limit (ok : LoopOK K m.line) (n : ℕ) (μ : ℝ) :
    Tendsto (m.meanJet K n μ) (𝓝[>] 0) (𝓝 (jet K n (filamentField μ 1 m.line 0 (2*π)))) := by
  obtain ⟨δ,hδ,inc⟩ := ok.compact.exists_cthickening_subset_open
    (isCompact_iff_compactSpace.mpr (show CompactSpace ↥K from inferInstance)).isClosed.isOpen_compl
    (by rintro _ ⟨t,rfl⟩; exact ok.2.2.2.1 t)
  let r := min δ (m.R/2)
  have hr : 0 < r := lt_min hδ (half_pos m.pos)
  have cl : m.Clear K r := ⟨hr,(min_le_right _ _).trans_lt (half_lt_self m.pos),
    Set.disjoint_left.mpr fun _ h => inc (cthickening_mono (min_le_left _ _) _ h)⟩
  have hc : ∀ᶠ p in 𝓝 (0 : DiskPoint), ContinuousAt (fun q => jet K n (m.field μ q)) p := by
    filter_upwards [closedBall_mem_nhds _ hr] with p hp
    exact jet_continuous n (m.smooth μ cl p hp)
  unfold meanJet
  simpa only [field,bundleField,bundlePath_zero,line] using disk_limit (g := fun q => jet K n (m.field μ q)) m.pos hc

end Mount

end PlasmaLean.Circular.CoilControl
