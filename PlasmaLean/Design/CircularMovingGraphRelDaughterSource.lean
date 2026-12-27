/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelDaughterMarginal

/-! # Jointly measurable gain densities for varying incident populations -/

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

open Collision

namespace ProductChart

variable {out : Space × Space → Direction → Space} (a : ProductChart out)

/-- The explicit formula gives jointly measurable representatives without
choosing exceptional momentum sets separately at each spacetime point. -/
theorem measurable_family {X : Type*} [MeasurableSpace X] {W : X → Space × Space → ℝ}
    (m : Measurable (Function.uncurry W)) :
    Measurable (Function.uncurry (fun x => a.marginal (W x))) := by
  let F (y : X × Space) (l : Space) (d : Direction) := a.full (W y.1) ((y.2,l),d)
  have b : Measurable (Function.uncurry (fun z : (X × Space) × Space => F z.1 z.2)) := by
    let u := fun z : ((X × Space) × Space) × Direction =>
      (((z.1.1.2,z.1.2),z.2) : Draw)
    have t : Measurable u :=
      (measurable_fst.fst.snd.prodMk measurable_fst.snd).prodMk measurable_snd
    have h := (direction_measurable a.smooth_jac.continuous.measurable).comp t
    have k := (direction_measurable a.smooth_backward.continuous.measurable).comp t
    exact h.mul (m.comp (measurable_fst.fst.fst.prodMk k))
  have r : StronglyMeasurable (Function.uncurry
      (fun y : X × Space => fun l => ∫ d, F y l d ∂isotropic)) :=
    b.stronglyMeasurable.integral_prod_right
  exact (r.integral_prod_right (ν := volume)).measurable

/-- The laboratory rate for a fixed pair of incident populations.
Signed inputs are permitted in the auxiliary regularizations. -/
def source (c q : ℝ) (f g : Space → ℝ) :=
  a.marginal (pairDensity (scaledRate c q) f g)

/-- The two local phase densities and a varying multiplier give a jointly
measurable laboratory source. -/
theorem source_measurable {X : Type*} [MeasurableSpace X] (c : ℝ) {q : X → ℝ}
    {f g : X → Space → ℝ} (mq : Measurable q)
    (mf : Measurable (Function.uncurry f)) (mg : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry (fun x => a.source c (q x) (f x) (g x))) := by
  refine a.measurable_family
    (W := fun x => pairDensity (scaledRate c (q x)) (f x) (g x)) ?_
  exact ((mq.comp measurable_fst).mul
    ((accepted_smooth c).continuous.measurable.comp measurable_snd)).mul
    ((mf.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (mg.comp (measurable_fst.prodMk measurable_snd.snd)))

variable {c q : ℝ} {f g : Space → ℝ}

/-- Identification with the gain measure for every bounded measurable observable. -/
theorem source_test (o : Channel out)
    (hc : c ∈ Icc (52000:ℝ) 52002) (hq : 0 ≤ q)
    (i : Population volume f) (j : Population volume g)
    {φ : Space → ℝ} (m : Measurable φ) {C : ℝ} (b : ∀ y, ‖φ y‖ ≤ C) :
    (∫ y, φ y * a.source c q f g y) =
      ∫ y, φ y ∂gain volume volume (scaledRate c q) out f g := by
  have h := scaledRate_bound hc q
  have t : Measurable (pairDensity (scaledRate c q) f g) :=
    h.meas.mul ((i.meas.comp measurable_fst).mul (j.meas.comp measurable_snd))
  have e := h.integrable i.finite j.finite
  have p : ∀ᵐ z ∂(volume : Measure Space).prod volume,
      0 ≤ pairDensity (scaledRate c q) f g z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae i.nonneg,
      Measure.quasiMeasurePreserving_snd.ae j.nonneg] with z hz ht
    exact mul_nonneg (mul_nonneg hq (accepted_range hc z).1) (mul_nonneg hz ht)
  rw [source,a.marginal_test t e m b,gain]
  exact (Emitter.cloud_test o.continuous.measurable
    (t.comp measurable_fst) (event_ae p) m).symm

/-- The explicit representative agrees almost everywhere with the canonical
Radon–Nikodym density. Thus its norm estimates apply to the same distribution. -/
theorem source_eq (o : Channel out)
    (hc : c ∈ Icc (52000:ℝ) 52002) (hq : 0 ≤ q)
    (i : Population volume f) (j : Population volume g) :
    a.source c q f g =ᵐ[volume] birthDensity (gain volume volume (scaledRate c q) out f g) := by
  have h := scaledRate_bound hc q
  have t : Measurable (pairDensity (scaledRate c q) f g) :=
    h.meas.mul ((i.meas.comp measurable_fst).mul (j.meas.comp measurable_snd))
  have e := h.integrable i.finite j.finite
  let := h.gain_finite (out := out) i.finite j.finite
  have ac := o.gain_ac le_rfl le_rfl c q f g
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (a.marginal_integrable t e)
    (birth_population _).finite ?_
  intro s ms _
  let φ : Space → ℝ := s.indicator (fun _ => 1)
  have b : ∀ y, ‖φ y‖ ≤ 1 := fun y => (norm_indicator_le_norm_self _ y).trans (by simp)
  have v := a.source_test o hc hq i j (φ := φ) (measurable_const.indicator ms) b
  rw [← birth_test ac] at v
  simp only [φ,← indicator_mul_left,← indicator_mul_right,one_mul,mul_one,
    integral_indicator ms] at v
  exact v

end ProductChart

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
