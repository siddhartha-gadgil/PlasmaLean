/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularDirichletModes
public import PlasmaLean.Design.CircularKernelScalar
public import PlasmaLean.Design.CircularSpectralTail
public import PlasmaLean.Design.CircularKernelRegular
public import PlasmaLean.Design.CircularSmoothingBound

/-! # Exact cutoff of summable Fourier series by periodic convolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

theorem scalar_wave (N q : ℕ) (a : ℂ) (x : ℝ) :
    (dirichlet N).scalar (fun t => (a*wave q t).re) x =
      if q ≤ N then (a*wave q x).re else 0 := by
  let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (a • ContinuousLinearMap.id ℝ ℂ)
  have c : Continuous (fun u => (dirichlet N).k u • wave q (x+u)) :=
    (dirichlet N).cont.smul (by unfold wave; fun_prop)
  have e := L.intervalIntegral_comp_comm (c.intervalIntegrable (0:ℝ) (2*π) (μ := volume))
  rw [dirichlet_wave] at e
  simp only [map_smul,smul_eq_mul] at e
  split_ifs at e ⊢
  · exact e
  · rw [map_zero] at e; exact e

theorem scalar_cut (N : ℕ) {a : ℕ → ℂ} (ha : SummableWaves a) (m x : ℝ) :
    (dirichlet N).scalar (fun t => m + series a t) x =
      m + ∑ i ∈ Finset.range N, (a (i+1)*wave (i+1) x).re := by
  rw [Kernel.scalar_series _ ha]
  congr 1
  rw [tsum_eq_sum (s := Finset.range N)]
  · refine Finset.sum_congr rfl ?_
    intro i hi
    rw [scalar_wave,ite_eq_left (show i+1 ≤ N from Finset.mem_range.mp hi)]
  · intro i hi
    rw [scalar_wave,ite_eq_right (show ¬ i+1 ≤ N from fun h => hi (Finset.mem_range.mpr h))]

theorem scalar_error {a : ℕ → ℂ} (ha : SummableWaves a) {m : ℕ} {M : ℝ}
    (h : Summable fun i : ℕ => ((i:ℝ)+1)^m*‖a (i+1)‖)
    (b : (∑' i : ℕ, ((i:ℝ)+1)^m*‖a (i+1)‖) ≤ M) (N : ℕ) (c t : ℝ) :
    |(c + series a t) - (dirichlet N).scalar (fun x => c + series a x) t| ≤
      M/((N:ℝ)+1)^m := by
  rw [scalar_cut _ ha,add_sub_add_left_eq_sub]
  exact series_tail h b N t

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
