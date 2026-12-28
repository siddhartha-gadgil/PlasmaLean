/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridIntegrals

/-! # Conditional generator identities against bounded Borel history observations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {w : Book → ℝ} {C : ℝ}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

omit p in
/-- Bounded history multipliers can be approximated simultaneously on
the history and its dominated marked law. -/
theorem approximate {w : Book → ℝ} {C : ℝ} (μ : Measure Book) [IsFiniteMeasure μ] (m : Measurable w)
    (b : ∀ x, ‖w x‖ ≤ C) :
    ∃ f : ℕ → C(Book,ℝ), (∀ n x, ‖f n x‖ ≤ C) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (w x)) := by
  have j : Integrable w μ := Integrable.of_bound m.aestronglyMeasurable C (ae_of_all _ b)
  obtain ⟨f,u,l,k⟩ := exists_seq_continuous_norm_le_tendsto_integral_norm_sub
    (μ:=fun _ : Unit => μ) (fun _ => j) b
  have h : TendstoInMeasure μ (fun n => ⇑(f n)) atTop w := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero
    have c := ENNReal.tendsto_ofReal (k ())
    rw [ENNReal.ofReal_zero] at c
    refine c.congr' (Eventually.of_forall fun n => ?_)
    have d := (l n ()).sub j
    dsimp only
    rw [eLpNorm_one_eq_lintegral_eNorm d.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm d]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun _ => norm_sub_rev _ _)
  obtain ⟨ns,_,v⟩ := h.exists_seq_tendsto_ae
  exact ⟨fun n => f (ns n),fun n => u _,v⟩

/-- A single measured generator identity holds for every bounded Borel
observation of the entire past, not just continuous multipliers. -/
theorem conditioned (h : a ≤ b) (g : u ∈ tests y i) (m : Measurable w)
    (v : ∀ x, ‖w x‖ ≤ C) :
    (∫ z, w (through a z) * u.1 (z b) ∂P) - (∫ z, w (through a z) * u.1 (z a) ∂P) =
      ∫ z in during (instant a) (instant b), w (through a z.1) * u.2.1 z.2 ∂Q := by
  have := p.finite
  obtain ⟨f,d,q⟩ := approximate (P.map (through a)) m v
  have k := (through_cont a).measurable
  have j := ae_of_ae_map k.aemeasurable q
  have l (c : Stamp) := Transition.multiplier_limit k (p.value_int g c) d j
  have r := Transition.multiplier_limit (k.comp measurable_fst)
    ((p.drift_int g).integrableOn (s:=during (instant a) (instant b))) d
    (ae_restrict_of_ae (p.lift j))
  refine tendsto_nhds_unique (((l b).sub (l a)).congr' (Eventually.of_forall fun n => ?_)) r
  let u₀ := BoundedContinuousFunction.mkOfBound (f n) (C+C)
    (fun x z => (dist_le_norm_add_norm _ _).trans (add_le_add (d n x) (d n z)))
  exact p.dynkin _ (mem_univ _) _ (mem_univ _) h _ g u₀

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
