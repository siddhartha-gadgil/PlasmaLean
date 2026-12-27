/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import PlasmaLean.Design.CircularMovingGraphRelFiberSplit

/-! # Momentum fibers of the six-species phase density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelFiber
open Fields MeasureTheory Set Filter Topology WaveZone Bath Burn.Rel.Mild
open Burn.Rel.Flight Burn.Rel.Flight.Species
open scoped ENNReal RealInnerProductSpace NNReal

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
include hp

theorem tensor (u : Lp ℝ p (volume : Measure Space)) (v : Fiber p) :
    MemLp (fun z : Phase => u z.1 * v z.2) p ν := by
  have a := (Lp.stronglyMeasurable u).measurable
  have b := (Lp.stronglyMeasurable v).measurable
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (nz p) hp
    (show AEStronglyMeasurable (fun z : Phase => u z.1 * v z.2) ν from ((a.comp measurable_fst).mul (b.comp measurable_snd)).aestronglyMeasurable)]
  simp_rw [eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
  rw [lintegral_prod_mul (show AEMeasurable (fun x => ‖u x‖ₑ ^ p.toReal) volume by fun_prop)
    (show AEMeasurable (fun x => ‖v x‖ₑ ^ p.toReal) Species.μ by fun_prop)]
  exact ENNReal.mul_lt_top
    ((memLp_iff_lintegral_rpow_eNorm_lt_top (nz p) hp a.aestronglyMeasurable).mp (Lp.memLp u))
    ((memLp_iff_lintegral_rpow_eNorm_lt_top (nz p) hp b.aestronglyMeasurable).mp (Lp.memLp v))

theorem onto : Function.Surjective (split hp) := by
  intro v
  refine Lp.induction hp (fun z => z ∈ range (split hp)) ?_ ?_
    (split hp).isometry.isClosedEmbedding.isClosed_range v
  · intro c s hs hμ
    rw [Lp.simpleFunc.coe_indicatorConst]
    let u := indicatorConstLp p hs hμ.ne (1 : ℝ)
    let r := tensor hp u c
    refine ⟨r.toLp _,?_⟩
    apply Lp.ext
    have e : ⇑u =ᵐ[volume] s.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
    have g : ⇑(indicatorConstLp p hs hμ.ne c) =ᵐ[volume] s.indicator (fun _ => c) :=
      indicatorConstLp_coeFn
    filter_upwards [e,g,bundle_ae hp (r.toLp _),Measure.ae_ae_of_ae_prod r.coeFn_toLp]
      with x a b d l
    rw [b]
    apply Lp.ext
    refine d.trans (EventuallyEq.trans l ?_)
    by_cases hx : x ∈ s
    · simp [a,hx]
    · simp [a,hx]
      exact (Lp.coeFn_zero ℝ p Species.μ).symm
  · rintro f g a b _ ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,by rw [map_add,hx,hy]⟩

def curry : Global p ≃ₗᵢ[ℝ] Bundle p := LinearIsometryEquiv.ofSurjective (split hp) (onto hp)

theorem curry_ae (u : Global p) :
    ∀ᵐ x : Space, ⇑(curry hp u x) =ᵐ[Species.μ] fun y => u (x,y) := bundle_ae hp u

end PlasmaLean.Circular.Construction.Flow.Persist.RelFiber
