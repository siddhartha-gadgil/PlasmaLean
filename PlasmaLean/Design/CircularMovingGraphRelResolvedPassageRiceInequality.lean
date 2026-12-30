/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceTelescoping

/-! # The Eulerian pairing is bounded by the expected number of changes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
namespace Matched
namespace Resolved
namespace Orbit
namespace Magnetic
namespace Passage

namespace Rice

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain Gross.Tree.Kinetic
open scoped Classical

variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}

open Gross.Tree Gross.Transition

variable {u : Jet Phase} {σ : ℝ}

theorem integrated_cost {f : Book → ℝ} {N : Book → ℝ≥0∞} (h : Integrable f P)
    (a : ∀ᵐ z ∂P, ENNReal.ofReal (f z) ≤ N z) :
    ENNReal.ofReal (∫ z, f z ∂P) ≤ ∫⁻ z, N z ∂P := by
  have k : Integrable (fun z => max (f z) 0) P := h.pos_part
  apply (ENNReal.ofReal_le_ofReal (integral_mono h k (fun _ => le_max_left _ _))).trans
  rw [ofReal_integral_eq_lintegral_ofReal k (ae_of_all _ fun _ => le_max_right _ _)]
  apply lintegral_mono_ae
  filter_upwards [a] with z w
  simpa using w

theorem mean_step (d : Cuts.Regular D) (m : MeasurableSet A) (p : Process D y i P)
    (t : u ∈ tests y i) (j : admissible D y i u) (σ : ℝ) (n : ℕ) :
    ENNReal.ofReal (-σ * ∫ z, bill u (side A) (held A n) z ∂P) ≤
    ∫⁻ z, passages A σ z ∂P := by
  obtain ⟨b,e⟩ := centered_eq m p t n
  have c : Integrable (bill u (side A) (held A n)) P :=
    bill_integrable d p t j (side_weight m) (prior_weight m n)
  have l : Integrable (fun z => σ * (centered A u n z -
      bill u (side A) (held A n) z)) P := (b.sub c).const_mul σ
  have g : -σ * (∫ z, bill u (side A) (held A n) z ∂P) =
       ∫ z, σ * (centered A u n z - bill u (side A) (held A n) z) ∂P := by
    rw [integral_const_mul,integral_sub b c,e]
    ring
  rw [g]
  apply integrated_cost l
  filter_upwards [step_cost d m p t j σ n] with z u
  exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal u)

theorem mean_lower (d : Cuts.Regular D) (a : Cuts.Regular A)
    (m : MeasurableSet A) (p : Process D y i P)
    (t : u ∈ tests y i) (j : admissible D y i u) (σ : ℝ) :
    ENNReal.ofReal (-σ * ∫ z, bill u (side A) (side A) z ∂P) ≤
    ∫⁻ z, passages A σ z ∂P :=
  le_of_tendsto (ENNReal.tendsto_ofReal (tendsto_const_nhds.mul (held_limit d a p m t j)))
    (Eventually.of_forall (mean_step d m p t j σ))

end Rice
end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
