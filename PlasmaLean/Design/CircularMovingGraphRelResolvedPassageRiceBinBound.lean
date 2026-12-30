/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceBinCharge

/-! # A per-history charge bound independent of the length of the bin -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Rel.Mild Mild.Pulse.Spatial Cuts
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open scoped Classical Interval
open Bath.Burn.Retain

namespace Orbit.Magnetic.Passage

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
    {u v : Jet Phase} {z : Book} {g : Phase → ℝ} {h χ : Space → ℝ} {C : ℝ}
open Resolved.Maximal

variable {ℓ M : ℝ} {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {A : Set Space}

variable {s Δ : ℝ} {a b : I}
namespace Bin

theorem point_bound (d : Cuts.Regular D) (p : Process D y i P) (e : u ∈ tests y i)
    (ab : a ≤ b) (pd : 0 < Δ) (len : (b:ℝ)-a = 2*Δ)
    (h : Space → ℝ) (c : ContDiff ℝ ∞ χ) (q : ∀ x, χ x ∈ Icc (0:ℝ) 1) (j : 0 ≤ C)
    (w : ∀ᵐ z ∂P, Throughout z (fun x => |u.1 x| ≤ C ∧ |u.2.1 x| ≤ C/Δ)) :
    ∀ᵐ z ∂P, ‖charge a b y i χ h u z‖ ≤ 4*C := by
  filter_upwards [w,held p,charge_eq d p ab e h c q] with z k z₀ j₀
  rw [j₀,Real.norm_eq_abs]
  have f (s : Phase) (x : ℝ) : |gap a χ h z s * x| ≤ |x| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (gap_le q _ _ _ _) (abs_nonneg _)).trans_eq (one_mul _)
  have l : |along (fun s => gap a χ h z s * u.2.1 s) a b z| ≤ 2*C := by
    rw [← Real.norm_eq_abs,along]
    have w₁ : volume (Ioc (a:ℝ) b ∩ lived z) < ⊤ :=
      (measure_mono inter_subset_left).trans_lt measure_Ioc_lt_top
    refine (norm_setIntegral_le_of_norm_le_const w₁ (fun t ht =>
      (Real.norm_eq_abs _).trans_le ((f _ _).trans (k.2.2 t ht.2).2))).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (measureReal_mono inter_subset_left measure_Ioc_lt_top.ne)
      (div_nonneg j pd.le)).trans_eq ?_
    simp only [Real.volume_real_Ioc,len,max_eq_left (show 0 ≤ 2*Δ by positivity)]
    field_simp
  have s := (f (travel z b) _).trans (z₀.all k b b.property).1
  have t := (f (travel z a) _).trans (z₀.all k a a.property).1
  exact (abs_sub _ _).trans ((add_le_add (abs_sub _ _) l).trans
    ((add_le_add_left (add_le_add s t) _).trans_eq (by ring)))

end Bin
end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
