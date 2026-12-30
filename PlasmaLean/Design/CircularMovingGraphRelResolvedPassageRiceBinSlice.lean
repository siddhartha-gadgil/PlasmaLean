/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceBinHeld

/-! # Occupations restricted to a closed time interval -/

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

def slice (a b : I) := {x : Phase | x.1 ∈ Icc (a:ℝ) b}

theorem slice_meas (a b : I) : MeasurableSet (slice a b) :=
  measurable_fst measurableSet_Icc

theorem restrict_clock (p : Held z) (a b : I) :
    along g a b z = along ((slice a b).indicator g) 0 10 z := by
  unfold along
  calc
    _ = ∫ t in (Icc (a:ℝ) b ∩ lived z), g (travel z t) :=
      setIntegral_congr_set (ae_eq_set_inter Ioc_ae_eq_Icc (by filter_upwards with t; exact Iff.rfl))
    _ = ∫ t in (Icc (0:ℝ) 10 ∩ lived z),
        (Icc (a:ℝ) b).indicator (fun t => g (travel z t)) t := by
      rw [setIntegral_indicator measurableSet_Icc,inter_comm (Icc (0:ℝ) 10 ∩ lived z),← inter_assoc,
        inter_eq_self_of_subset_left (Icc_subset_Icc a.property.1 b.property.2)]
    _ = ∫ t in (Icc (0:ℝ) 10 ∩ lived z), (slice a b).indicator g (travel z t) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_Icc.inter
        (show MeasurableSet (lived z) from measurableSet_Ioc))] with t m
      simp only [indicator,slice,mem_ofPred,p.clock t m.2]
    _ = _ :=
      setIntegral_congr_set (ae_eq_set_inter Ioc_ae_eq_Icc.symm (by filter_upwards with t; exact Iff.rfl))

theorem mean (d : Cuts.Regular D) (p : Process D y i P) (a b : I)
    (m : Measurable g) (k : Integrable g (occupied D y i 0 10)) :
    Integrable (along g a b) P ∧
    (∫ z, along g a b z ∂P) = ∫ x in slice a b, g x ∂occupied D y i 0 10 := by
  have h := m.indicator (slice_meas a b)
  have w := k.indicator (slice_meas a b)
  have e : (along g a b) =ᵐ[P] along ((slice a b).indicator g) 0 10 :=
    (held p).mono fun _ q => restrict_clock q a b
  refine ⟨(along_int p h w).congr e.symm,?_⟩
  rw [integral_congr_ae e,signed_mean d p h w,integral_indicator (slice_meas a b)]

end Bin
end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
