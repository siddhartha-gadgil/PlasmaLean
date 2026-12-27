/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelDaughterSquare

/-! # The reaction gain estimate for squared momentum norms -/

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

variable {out : Space × Space → Direction → Space} {μ ν : Measure Space}
    {f g f' g' : Space → ℝ} {c q C : ℝ}

/-- A strictly positive compression constant is always available by enlargement. -/
theorem compression_pos : ∃ C : ℝ, 0 < C ∧ ∀ out, Channel out → Compression out C := by
  obtain ⟨C,p,h⟩ := compression
  refine ⟨C+1,by positivity,?_⟩
  intro out o μ ν hm hn c s
  refine (h out o hm hn c s).trans ?_
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

/-- Restricting the integration domain preserves a finite phase box. -/
theorem Weight.restrict {Z : Type} [MeasurableSpace Z] {ζ : Measure Z} {w : Z → ℝ}
    (h : Weight ζ w) (s : Set Z) : Weight (ζ.restrict s) w := by
  obtain ⟨K,p,b⟩ := h.bound
  exact ⟨h.meas,ae_restrict_of_ae h.nonneg,h.finite.restrict, K,p,ae_restrict_of_ae b⟩

/-- Null sets in either incident pair remain null after attaching the angle. -/
theorem event_ae {P : Space × Space → Prop} (h : ∀ᵐ z ∂μ.prod ν, P z) :
    ∀ᵐ y : Draw ∂((μ.prod ν).prod isotropic), P y.1 :=
  Measure.quasiMeasurePreserving_fst.ae h

/-- The physical event weight satisfies the conditions of the transport estimate. -/
theorem Weight.event (i : Weight μ f) (j : Weight ν g)
    (hc : c ∈ Icc (52000:ℝ) 52002) (hq : 0 ≤ q) :
    Weight ((μ.prod ν).prod isotropic)
      (fun y : Draw => pairDensity (scaledRate c q) f g y.1) := by
  have h := scaledRate_bound hc q
  refine ⟨(h.meas.mul ((i.meas.comp measurable_fst).mul
    (j.meas.comp measurable_snd))).comp measurable_fst,?_,
    h.lift_integrable i.finite j.finite,?_⟩
  · refine event_ae (P := fun z => 0 ≤ pairDensity (scaledRate c q) f g z) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae i.nonneg,
      Measure.quasiMeasurePreserving_snd.ae j.nonneg] with y a b
    exact mul_nonneg (mul_nonneg hq (accepted_range hc y).1) (mul_nonneg a b)
  · obtain ⟨A,t,a⟩ := i.bound
    obtain ⟨B,u,b⟩ := j.bound
    refine ⟨‖q‖ * 16.9 * (A*B),by positivity,?_⟩
    refine event_ae (P := fun z => ‖pairDensity (scaledRate c q) f g z‖ ≤
      ‖q‖ * 16.9 * (A*B)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae a,
      Measure.quasiMeasurePreserving_snd.ae b] with y hy ht
    rw [pairDensity,norm_mul,norm_mul]
    exact mul_le_mul (h.bound y) (mul_le_mul hy ht (norm_nonneg _) t)
      (by positivity) (by positivity)

/-- Squared L² norms of finite phase boxes are genuine integrals. -/
theorem Weight.sq (i : Weight μ f) : Integrable (fun x => f x ^ 2) μ := by
  obtain ⟨_,_,b⟩ := i.bound
  simp only [pow_two]
  exact i.finite.mul_bdd i.meas.aestronglyMeasurable b

/-- Pointwise squared difference estimate for an arbitrary bounded rate. -/
theorem pair_sq_bound {k : Space × Space → ℝ} {M : ℝ} (r : BoundedPair k M)
    (f g f' g' : Space → ℝ) (x : Space × Space) :
    (pairDensity k f g x - pairDensity k f' g' x)^2 ≤
      2*M^2*((f x.1-f' x.1)^2*g x.2^2 + f' x.1^2*(g x.2-g' x.2)^2) := by
  rw [pairDensity,pairDensity,← mul_sub,mul_pow]
  have a : k x ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (r.bound x) 2
  refine (mul_le_mul_of_nonneg_right a (sq_nonneg _)).trans ?_
  rw [mul_assoc,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [sq_nonneg ((f x.1-f' x.1)*g x.2 - f' x.1*(g x.2-g' x.2))]

/-- The integral estimate factors into the two separate incoming square integrals. -/
theorem Weight.pair_square [SFinite μ] [SFinite ν] {k : Space × Space → ℝ} {M : ℝ}
    (r : BoundedPair k M) (i : Weight μ f) (j : Weight ν g)
    (i' : Weight μ f') (j' : Weight ν g') :
    (∫ x, (pairDensity k f g x - pairDensity k f' g' x)^2 ∂μ.prod ν) ≤
      2*M^2*((∫ x, (f x - f' x)^2 ∂μ)*(∫ x, g x ^ 2 ∂ν) +
        (∫ x, f' x ^ 2 ∂μ)*(∫ x, (g x - g' x)^2 ∂ν)) := by
  have a := (i.diff_sq i').mul_prod j.sq
  have b := i'.sq.mul_prod (j.diff_sq j')
  rw [← integral_prod_mul,← integral_prod_mul,← integral_add a b,← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((a.add b).const_mul _) (ae_of_all _ (pair_sq_bound r f g f' g'))

/-- Strong L² local gain estimate for either boosted daughter, including
the full angle average. The same constant works over every incident cap. -/
theorem Compression.lipschitz_two [SFinite μ] [SFinite ν] (r : Compression out C)
    (o : Channel out) (hm : μ ≤ volume) (hn : ν ≤ volume) (p : 0 < C)
    (hc : c ∈ Icc (52000:ℝ) 52002) (hq : 0 ≤ q)
    (i : Weight μ f) (j : Weight ν g) (i' : Weight μ f') (j' : Weight ν g') :
    (∫ x, (birthDensity (gain μ ν (scaledRate c q) out f g) x -
      birthDensity (gain μ ν (scaledRate c q) out f' g') x)^2) ≤
      C * (2*(‖q‖*16.9)^2*((∫ x, (f x - f' x)^2 ∂μ)*(∫ x, g x ^ 2 ∂ν) +
        (∫ x, f' x ^ 2 ∂μ)*(∫ x, (g x - g' x)^2 ∂ν))) := by
  rw [gain_active,gain_active μ ν out c q f' g']
  have a := i.event j hc hq
  have b := i'.event j' hc hq
  refine ((a.restrict _).transport_square (b.restrict _) o.continuous.measurable
    p (r hm hn c)).trans (mul_le_mul_of_nonneg_left ?_ p.le)
  refine (setIntegral_le_integral (a.diff_sq b) (ae_of_all _ fun _ => sq_nonneg _)).trans ?_
  have t := integral_fun_fst (μ := μ.prod ν) (ν := isotropic)
    (fun x => (pairDensity (scaledRate c q) f g x - pairDensity (scaledRate c q) f' g' x)^2)
  rw [probReal_univ,one_smul] at t
  exact t.le.trans (Weight.pair_square (scaledRate_bound hc q) i j i' j')

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
