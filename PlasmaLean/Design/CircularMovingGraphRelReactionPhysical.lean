/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionBox

/-! # The physical collision law on a separate bound for the two fuels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species
open scoped ENNReal

variable {p : ℝ≥0∞} {out : Outcome} {P : Parameters} {u : Fiber p}

/-- The cap imposes no artificial cutoff on an accepted physical reaction. -/
theorem draws_active (c : ℝ) :
    draws.restrict (active c) =
      (((volume : Measure Space).prod volume).prod isotropic).restrict (active c) := by
  have h : active c ⊆ incomingBox ×ˢ (univ : Set Direction) := by
    intro y hy
    exact ⟨mem_closedBall_zero_iff.mpr (accepted_cap hy).le,mem_univ _⟩
  have e := Measure.prod_restrict (μ := (volume : Measure Space).prod volume)
    (ν := isotropic) incomingBox univ
  rw [Measure.restrict_univ] at e
  rw [draws,cap,Measure.prod_restrict,← incoming_prod,e,Measure.restrict_restrict_of_subset h]

/-- Any a.e. choice of representative on the two incoming caps gives exactly
the same outcome measure as the corresponding unrestricted reaction law. -/
theorem law_eq (out : Outcome) {f g : Space → ℝ}
    (i : feed P u 0 =ᵐ[cap] f) (j : feed P u 1 =ᵐ[cap] g) :
    law P out u = gain volume volume (scaledRate P.c P.q) out f g := by
  rw [law,gain_active,gain_active,← draws_active,Emitter.cloud,Emitter.cloud]
  have e : ∀ᵐ z ∂cap.prod cap, pairDensity (scaledRate P.c P.q) (feed P u 0)
      (feed P u 1) z = pairDensity (scaledRate P.c P.q) f g z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae i,
      Measure.quasiMeasurePreserving_snd.ae j] with z a b
    rw [pairDensity,pairDensity,a,b]
  apply congrArg (Measure.map (Function.uncurry out))
  apply withDensity_congr_ae
  exact ae_restrict_of_ae ((event_ae e).mono fun _ a => congrArg ENNReal.ofReal a)

/-- The physical condition concerns only the two fuel populations on the
accepted window. Other species may already exceed their initial ceiling. -/
def Fuels (P : Parameters) (u : Fiber p) : Prop :=
  ∀ i : Fin 6, i = 0 ∨ i = 1 → ∀ᵐ x ∂cap, u (i,x) ∈ Icc 0 P.A

/-- A common small box suffices for the separate fuel condition. -/
theorem fuels_of_box {M : ℝ} (h : Mild.Box M u) (b : M ≤ P.A) : Fuels P u :=
  fun i _ => ae_restrict_of_ae (species_ae (Mild.Box.mono h b) i)

/-- The two incident distributions are unmodified on the physical box. -/
theorem Fuels.fixed (h : Fuels P u) (i : Fin 6) (v : i = 0 ∨ i = 1) :
    feed P u i =ᵐ[cap] fun x => u (i,x) := by
  filter_upwards [h i v,ae_restrict_of_ae (species_ae (Mild.clip_ae P.A u) i)] with x f e
  rw [feed,e,Function.comp_apply,Mild.bound,min_eq_left f.2,max_eq_left f.1]

/-- All four local outcome measures are precisely the physical collision
measures for the actual fiber, without an artificial cutoff or clipping. -/
theorem Fuels.law (h : Fuels P u) (out : Outcome) :
    Reaction.law P out u = gain volume volume (scaledRate P.c P.q) out
      (fun x => u (0,x)) (fun x => u (1,x)) :=
  law_eq out (h.fixed 0 (Or.inl rfl)) (h.fixed 1 (Or.inr rfl))

/-- A zero extension of the incident cap gives a finite population even for
a square-integrable fiber with no global mass estimate. -/
theorem Fuels.population (h : Fuels P u) (i : Fin 6) (v : i = 0 ∨ i = 1) :
    Population volume (fuelBox.indicator fun x => u (i,x)) := by
  have c : MeasurableSet fuelBox := measurableSet_closedBall
  have m : Measurable (fun x : Space => u (i,x)) :=
    (Lp.stronglyMeasurable u).measurable.comp (measurable_const.prodMk measurable_id)
  refine ⟨m.indicator c,?_,(integrable_indicator_iff c).mpr
    ((feed_weight P u i).finite.congr (h.fixed i v))⟩
  filter_upwards [(ae_restrict_iff' c).mp (h i v)] with x p
  by_cases d : x ∈ fuelBox
  · rw [indicator_of_mem d]
    exact (p d).1
  · rw [indicator_of_notMem d]

/-- Windowing the incident functions does not alter a single value of
the accepted pair density. -/
theorem pair_window (c q : ℝ) (f g : Space → ℝ) :
    pairDensity (scaledRate c q) (fuelBox.indicator f) (fuelBox.indicator g) =
      pairDensity (scaledRate c q) f g := by
  ext z
  by_cases d : z ∈ incomingBox
  · rw [incoming_prod] at d
    rw [pairDensity,pairDensity,indicator_of_mem d.1,indicator_of_mem d.2]
  · exact (not_ne_iff.mp (mt (fun h => pair_support c q
      (fuelBox.indicator f) (fuelBox.indicator g) h) d)).trans
        (not_ne_iff.mp (mt (fun h => pair_support c q f g h) d)).symm

/-- Identification with the jointly measurable Jacobian integral for each
boosted daughter on the physical two-fuel box. -/
theorem Fuels.birth (h : Fuels P u) (a : ProductChart out) (o : Channel out) :
    density P out u =ᵐ[volume] a.source P.c P.q (fun x => u (0,x)) (fun x => u (1,x)) := by
  have e := a.source_eq o P.hc P.hq
    (h.population 0 (Or.inl rfl)) (h.population 1 (Or.inr rfl))
  rw [ProductChart.source,pair_window,gain,pair_window] at e
  rw [density,h.law,gain,ProductChart.source]
  exact e.symm

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
