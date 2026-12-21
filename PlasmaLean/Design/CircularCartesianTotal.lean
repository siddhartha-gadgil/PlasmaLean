/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCartesianField
public import PlasmaLean.Design.CircularBundlePressure

/-! # Total external volume current and its incident field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

variable {K : Set Space} {N : ℕ} (m : Fin N → Mount) {ρ : ℝ}

def totalCurrent (ρ : ℝ) (b : Fin N → ℝ) (y : Space) :=
  ∑ i, (m i).volumeCurrent ρ (b i) y

theorem total_integrable (clear : ∀ i, (m i).Clear K ρ) (b : Fin N → ℝ) :
    Integrable (totalCurrent m ρ b) :=
  integrable_finsetSum Finset.univ fun i _ => (m i).current_integrable (clear i).2.1 (b i)

theorem total_weak (clear : ∀ i, (m i).Clear K ρ) (b : Fin N → ℝ)
    {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) :
    (∫ x, fderiv ℝ φ x (totalCurrent m ρ b x)) = 0 := by
  have e := fun i => (m i).cartesian_weak (clear i).2.1 (b i) hφ
  simp only [totalCurrent,map_sum]
  rw [integral_finsetSum _ (fun i _ => (e i).1)]
  exact Finset.sum_eq_zero fun i _ => (e i).2

theorem total_field (clear : ∀ i, (m i).Clear K ρ) (μ : ℝ) (b : Fin N → ℝ)
    {x : Space} (hx : ∀ i, x ∉ (m i).tube ρ) :
    Integrable (fun y => currentKernel x y (totalCurrent m ρ b y)) ∧
    volumeField μ (totalCurrent m ρ b) x = ∑ i, (m i).winding μ ρ (b i) x := by
  have e := fun i => (m i).cartesian_field (clear i).2.1 μ (b i) (hx i)
  have sum (y : Space) : currentKernel x y (totalCurrent m ρ b y) =
      ∑ i, currentKernel x y ((m i).volumeCurrent ρ (b i) y) := by
    simp only [currentKernel,totalCurrent,← crossBilinear_apply,map_sum,
      sum_apply,Finset.smul_sum]
  simp only [volumeField,sum]
  refine ⟨integrable_finsetSum _ (fun i _ => (e i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (e i).1),Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => (e i).2

theorem total_jet (clear : ∀ i, (m i).Clear K ρ) (μ : ℝ) (b : Fin N → ℝ) (n : ℕ) :
    jet K n (fun x => ∑ i, (m i).winding μ ρ (b i) x) =
      jet K n (volumeField μ (totalCurrent m ρ b)) := by
  let B := fun x => ∑ i, (m i).winding μ ρ (b i) x
  let H := volumeField μ (totalCurrent m ρ b)
  have near (x) (hx : x ∈ K) : B =ᶠ[𝓝 x] H := by
    have h : ∀ᶠ y in 𝓝 x, ∀ i, y ∉ (m i).tube ρ :=
      eventually_all.mpr fun i => Metric.isClosed_cthickening.isOpen_compl.mem_nhds
        (fun h => Set.disjoint_left.mp (clear i).2.2 h hx)
    exact h.mono fun y hy => (total_field m clear μ b hy).2.symm
  have sb (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ B x := by
    apply ContDiffAt.sum
    intro i _
    rw [Mount.winding_field]
    exact (contDiffAt_const (c := b i)).smul
      (disk_smooth (clear i).2.1 ((m i).smooth μ (clear i)) x hx)
  have sh : ∀ x ∈ K, ContDiffAt ℝ ∞ H x :=
    fun x hx => (sb x hx).congr_of_eventuallyEq (near x hx).symm
  funext i
  apply ContinuousMap.ext
  intro x
  rw [jet_apply sb,jet_apply sh]
  have h : B =ᶠ[𝓝[univ] (x : Space)] H := by simpa using near x x.property
  simpa only [iteratedFDerivWithin_univ] using
    h.iteratedFDerivWithin_eq (𝕜 := ℝ) (near x x.property).eq_of_nhds i.val

end PlasmaLean.Circular.CoilControl
