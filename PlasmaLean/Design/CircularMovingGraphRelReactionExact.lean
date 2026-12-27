/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionPhysical

/-! # The unmodified physical reaction in the six momentum components -/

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

variable {p : ℝ≥0∞} {P : Parameters} {u : Fiber p}

/-- Passage from cap marginals to the full hazard requires only agreement
of the populations on the cap, since the kernel itself vanishes outside. -/
theorem removal_full {f g F G : Space → ℝ} {k : Space × Space → ℝ}
    (s : ∀ z, k z ≠ 0 → z ∈ fuelBox ×ˢ fuelBox)
    (i : f =ᵐ[cap] F) (j : g =ᵐ[cap] G) :
    fuelBox.indicator (removal cap k f g) =ᵐ[volume] removal volume k F G := by
  have c : MeasurableSet fuelBox := measurableSet_closedBall
  filter_upwards [(ae_restrict_iff' c).mp i] with x e
  by_cases h : x ∈ fuelBox
  · rw [indicator_of_mem h,removal_eq,removal_eq,cap,← integral_indicator c]
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' c).mp j] with y d
    by_cases b : y ∈ fuelBox
    · rw [indicator_of_mem b,pairDensity,pairDensity,e h,d b]
    · have a : k (x,y) = 0 := not_ne_iff.mp fun v => b (s _ v).2
      rw [indicator_of_notMem b,pairDensity,a,zero_mul]
  · rw [indicator_of_notMem h,removal_eq]
    symm
    apply integral_eq_zero_of_ae
    exact ae_of_all _ fun y => by
      have a : k (x,y) = 0 := not_ne_iff.mp fun v => h (s _ v).1
      simp only [pairDensity,a,zero_mul,Pi.zero_apply]

/-- The scaled channel and its transpose have the same incoming support. -/
theorem scaled_support (P : Parameters) (z : Space × Space) (h : scaledRate P.c P.q z ≠ 0) :
    z ∈ fuelBox ×ˢ fuelBox := by
  have v : accepted P.c z ≠ 0 := fun e => h (by rw [scaledRate,e,mul_zero])
  rw [← incoming_prod]
  exact mem_closedBall_zero_iff.mpr (accepted_cap v).le

/-- Both losses are the physical input density times the opposite species'
collision hazard, without truncation of the integral or the population. -/
theorem Fuels.losses (h : Fuels P u) :
    (density P takeD u =ᵐ[volume] removal volume (scaledRate P.c P.q)
      (fun x => u (0,x)) (fun x => u (1,x))) ∧
    (density P takeT u =ᵐ[volume] removal volume (scaledRate P.c P.q ∘ Prod.swap)
      (fun x => u (1,x)) (fun x => u (0,x))) := by
  have d := h.fixed 0 (Or.inl rfl)
  have t := h.fixed 1 (Or.inr rfl)
  refine ⟨(loss_D P u).trans (removal_full (scaled_support P) d t),
    (loss_T P u).trans (removal_full (fun z e => ?_) t d)⟩
  have g := scaled_support P z.swap e
  exact ⟨g.2,g.1⟩

/-- The local physical reaction vector. Neither the loss integrals nor the
Jacobian formulas for the two gains use the amplitude ceiling. -/
def physical (P : Parameters) (f g : Space → ℝ) (z : Flight.Species.Momentum) :=
  place 4 (heliumChart.source P.c P.q f g) z +
    place 5 (neutronChart.source P.c P.q f g) z -
    (place 0 (removal volume (scaledRate P.c P.q) f g) z +
      place 1 (removal volume (scaledRate P.c P.q ∘ Prod.swap) g f) z)

/-- Under the two fuel bounds the exact physical expression agrees with the
clipped reaction vector, regardless of the amplitude of other species. -/
theorem Fuels.net (h : Fuels P u) :
    Reaction.net P u =ᵐ[Flight.Species.μ] physical P (fun x => u (0,x)) (fun x => u (1,x)) := by
  obtain ⟨d,t⟩ := h.losses
  apply all_species_ae
  intro i
  filter_upwards [d,t,h.birth heliumChart channels.1,h.birth neutronChart channels.2]
    with x a b c e
  simp only [Reaction.net,physical,place,a,b,c,e]

/-- The globally Lipschitz operator is the unmodified physical reaction
on every admissible pair of fuels. -/
theorem Fuels.raw (h : Fuels P u) (hp : p = 1 ∨ p = 2) :
    ⇑(Reaction.raw P hp u) =ᵐ[Flight.Species.μ]
      physical P (fun x => u (0,x)) (fun x => u (1,x)) :=
  (raw_ae P hp u).trans h.net

/-- The loss shift changes only the linear term. -/
theorem Fuels.shifted [Fact (1 ≤ p)] (h : Fuels P u) (hp : p = 1 ∨ p = 2)
    (θ : Activation p) (ρ t : ℝ) :
    ⇑(Reaction.shifted P hp θ ρ t u) =ᵐ[Flight.Species.μ] fun z => ρ * u z +
      θ.value t u * physical P (fun x => u (0,x)) (fun x => u (1,x)) z := by
  filter_upwards [shifted_ae P hp θ ρ t u,h.net] with z e f
  rw [e,f]

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
