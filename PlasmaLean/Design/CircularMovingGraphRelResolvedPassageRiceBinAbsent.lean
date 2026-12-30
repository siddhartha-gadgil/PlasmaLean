/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceBinCharge
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceBinFront

/-! # An interval missed by the path contributes zero -/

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

theorem outside (ab : a ≤ b) (w : Held z) (f : ¬(Icc (a:ℝ) b ∩ live z).Nonempty) :
    travel z b = travel z a := by
  have le : (a:ℝ) ≤ b := ab
  by_cases h : (b:ℝ) ≤ (z first).1
  · exact (w.enter _ b.property h).trans (w.enter _ a.property (le.trans h)).symm
  have q : (z last).1 ≤ a := by
    by_contra! q
    exact f ⟨max (a:ℝ) (z first).1,
      ⟨le_max_left _ _,max_le le (le_of_not_ge h)⟩,le_max_right _ _,max_le q.le w.order⟩
  exact (w.leave _ b.property (q.trans le)).trans (w.leave _ a.property q).symm

theorem vanishes (ab : a ≤ b) (w : Held z)
    (e : charge a b y i χ h u z =
      gap a χ h z (travel z b) * u.1 (travel z b) - gap a χ h z (travel z a) * u.1 (travel z a) -
      along (fun x => gap a χ h z x * u.2.1 x) a b z)
    (f : (Icc (a:ℝ) b ∩ live z).Nonempty →
      ∀ t ∈ Icc (a:ℝ) b, ExactAt a χ h u z (travel z t)) :
    charge a b y i χ h u z = 0 := by
  have l : along (fun x => gap a χ h z x * u.2.1 x) a b z = 0 := by
    unfold along
    refine (integral_congr_ae (g:=fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.inter
      (show MeasurableSet (lived z) from measurableSet_Ioc))] with t ht
    have t₁ := Ioc_subset_Icc_self ht.1
    exact mul_eq_zero.mpr ((f ⟨t,t₁,Ioc_subset_Icc_self ht.2⟩ t t₁).imp_right And.right)
  rw [e,l,sub_zero]
  by_cases z₀ : (Icc (a:ℝ) b ∩ live z).Nonempty
  · have v (t : ℝ) (m : t ∈ Icc (a:ℝ) b) : gap a χ h z (travel z t) * u.1 (travel z t) = 0 :=
      mul_eq_zero.mpr ((f z₀ t m).imp_right And.left)
    rw [v _ (left_mem_Icc.mpr ab),v _ (right_mem_Icc.mpr ab),sub_zero]
  rw [outside ab w z₀,sub_self]

end Bin
end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
