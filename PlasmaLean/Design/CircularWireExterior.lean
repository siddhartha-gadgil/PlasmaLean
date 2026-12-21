/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWireMass
public import PlasmaLean.Design.CircularWireSmooth

/-! # Exact agreement off the wires -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

open Metric
variable {r : ℝ} {f : ℝ → ℝ} {γ : ℝ → Space} {x : Space}

theorem wire_exterior (hr : 0 < r) (cf : ContDiff ℝ ∞ f)
    (out : ∀ s, r^2 ≤ s → f s = (Real.sqrt s ^ 3)⁻¹)
    (hx : x ∉ cthickening r (range γ)) (μ b : ℝ) :
    wireField f μ b γ x = filamentField μ b γ 0 (2*π) x ∧ wireCurrent f b γ x = 0 := by
  have far (t : ℝ) : r^2 ≤ ‖x - γ t‖^2 := by
    have h : r < dist x (γ t) := lt_of_not_ge fun h =>
      hx (mem_cthickening_of_dist_le x (γ t) r _ (mem_range_self t) h)
    rw [dist_eq_norm] at h
    exact pow_le_pow_left₀ hr.le h.le _
  constructor
  · unfold wireField filamentField
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    simp only [wireKernel, out _ (far t), sqrt_sq (norm_nonneg _),filamentKernel,
      ← crossBilinear_apply,map_smul]
  · have z (t) : wireWeight f (‖x - γ t‖^2) = 0 := wire_out hr cf out (far t)
    simp [wireCurrent,z]

theorem wire_jet {K : Set Space} {N : ℕ} {c : Fin N → ℝ → Space}
    (ok : ∀ i, LoopOK K (c i)) (hr : 0 < r) (cf : ContDiff ℝ ∞ f)
    (out : ∀ s, r^2 ≤ s → f s = (Real.sqrt s ^ 3)⁻¹)
    (clear : ∀ i, Disjoint (cthickening r (range (c i))) K) (μ : ℝ) (b : Fin N → ℝ) (n : ℕ) :
    jet K n (fun x => ∑ i, wireField f μ (b i) (c i) x) =
      jet K n (fun x => ∑ i, filamentField μ (b i) (c i) 0 (2*π) x) := by
  let W := fun x => ∑ i, wireField f μ (b i) (c i) x
  let B := fun x => ∑ i, filamentField μ (b i) (c i) 0 (2*π) x
  have eq (x) (hx : x ∈ K) : W =ᶠ[𝓝 x] B := by
    have h : ∀ᶠ y in 𝓝 x, ∀ i, y ∉ cthickening r (range (c i)) :=
      eventually_all.mpr fun i => isClosed_cthickening.isOpen_compl.mem_nhds
        (fun h => Set.disjoint_left.mp (clear i) h hx)
    exact h.mono fun _ hy => Finset.sum_congr rfl fun i _ =>
      (wire_exterior hr cf out (hy i) μ (b i)).1
  have sm : ContDiff ℝ ∞ W := ContDiff.sum fun i _ => wireField_smooth cf (ok i) μ (b i)
  have sb : ∀ x ∈ K, ContDiffAt ℝ ∞ B x :=
    fun x hx => sm.contDiffAt.congr_of_eventuallyEq (eq x hx).symm
  funext i
  apply ContinuousMap.ext
  intro x
  rw [jet_apply (f := W) (fun _ _ => sm.contDiffAt),jet_apply sb]
  have h : W =ᶠ[𝓝[univ] (x : Space)] B := by simpa using eq x x.property
  simpa only [iteratedFDerivWithin_univ] using h.iteratedFDerivWithin_eq (𝕜 := ℝ) (eq x x.property).eq_of_nhds i.val

end PlasmaLean.Circular.CoilControl
