/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularResponseBound
public import PlasmaLean.Design.CircularCriticalLimit

/-! # Strong first variation of maximal-period pressure traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {K B X Y O : ℝ × ℝ → Space} {w : ℝ × ℝ → ℝ} {m a b t ι : ℝ}

/-- An exact surface law almost everywhere at the largest admissible period. -/
def CriticalField (K B : ℝ × ℝ → Space) (t : ℝ) (O : ℝ × ℝ → Space) : Prop :=
  ClosedLift K O (criticalPeriod (pressureMetric K B t)) ∧
    ∀ᵐ q ∂angleCell, ‖O q‖^2 - ‖B q‖^2 = 2*t

variable {R z : ℝ → ℝ → ℝ}

theorem IrrationalTorus.critical_field (h : IrrationalTorus p R z ι) (hh : IsHarmonic p)
    (ht : 0 < t) : ∃ O, CriticalField (torusMap R z) (target p ∘ torusMap R z) t O :=
  (h.critical_trace hh ht).2.1.realize

private theorem response_limit {f : ℝ → ℝ} {M : ℝ} {Z : ℝ → ℝ × ℝ → Space}
    (wp : ∀ q, 0 ≤ w q)
    (lim : Tendsto (fun t => (4*π+a*t-f t)/t^2) (𝓝[>] 0) (𝓝 (-b)))
    (bound : ∀ t, 0 < t →
      (∫ q, responseDensity w (Z t) B X t q ∂angleCell) ≤
      (1+t*M)*(4*π*(4*π+a*t-f t)) - t^2*(-4*π*b)) :
    Tendsto (fun t => (∫ q, responseDensity w (Z t) B X t q ∂angleCell)/t^2)
      (𝓝[>] 0) (𝓝 0) := by
  have z : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have small : Tendsto (fun t => (1+t*M)*(4*π*((4*π+a*t-f t)/t^2)) - (-4*π*b))
      (𝓝[>] 0) (𝓝 0) := by
    convert (((z.mul_const M).const_add 1).mul (lim.const_mul (4*π))).sub_const (-4*π*b)
      using 2
    ring
  refine squeeze_zero' (Eventually.of_forall fun t =>
    div_nonneg (integral_nonneg (fun q => mul_nonneg (wp q) (sq_nonneg _))) (sq_nonneg _)) ?_ small
  filter_upwards [self_mem_nhdsWithin] with t ht
  have pt : 0 < t := ht
  apply (div_le_div_of_nonneg_right (bound t pt) (sq_nonneg _)).trans_eq
  field_simp

/-- The same first variation works for every choice of maximal-period field.
The clock weight has a strictly positive uniform lower bound. -/
theorem IrrationalTorus.strong_response (h : IrrationalTorus p R z ι) (hh : IsHarmonic p) :
    let K := torusMap R z
    let B := target p ∘ K
    ∃ (w : ℝ × ℝ → ℝ) (X : ℝ × ℝ → Space) (δ a : ℝ),
      0 < δ ∧ ContDiff ℝ 10 w ∧ TraceForm K X 13 a ∧
      (∀ q, δ ≤ w q ∧ fderiv ℝ K q (ι,1) = w q • B q ∧ ⟪X q,B q⟫ = 1) ∧
      (∀ t O, CriticalField K B t O → 0 < t →
        Integrable (responseDensity w O B X t) angleCell ∧
        traceEnergy w O B = 4*π*(4*π+a*t-criticalPeriod (pressureMetric K B t))) ∧
      ∀ Z : ℝ → ℝ × ℝ → Space, (∀ t, 0 < t → CriticalField K B t (Z t)) →
        Tendsto (fun t => (∫ q, responseDensity w (Z t) B X t q ∂angleCell)/t^2)
          (𝓝[>] 0) (𝓝 0) := by
  intro K B
  obtain ⟨w,δ,pδ,cw,wx,wt,d⟩ := h.smooth_clock
  have dk : ∀ q, fderiv ℝ K q (ι,1) = w q • B q := fun q => (d q).2
  have wp (q) := pδ.le.trans (d q).1
  obtain ⟨C,m,pc,_,⟨X,Y,a,b,c,d',hx,hy,dot,eq⟩,approx⟩ := h.critical_expansion_jet hh
  let f := fun s => criticalPeriod (pressureMetric K B s)
  have lim : Tendsto (fun t => (4*π+a*t-f t)/t^2) (𝓝[>] 0) (𝓝 (-b)) :=
    critical_limit pc eq approx
  have seed : ClosedLift K B (4*π) := (h.seed_form hh).lipschitz_potential
  have x : ClosedLift K X a := (hx.of_le (show 1 ≤ 13 by norm_num)).lipschitz_potential
  have y : ClosedLift K Y b := (hy.of_le (show 1 ≤ 9 by norm_num)).lipschitz_potential
  obtain ⟨iw,iX⟩ := x.coefficient_integrals y dk dot
  obtain ⟨β,M,_,cb,bd,test⟩ := h.transverse_test hx cw wx wt dk
  have step (t : ℝ) (O) (o : CriticalField K B t O) (pt : 0 < t) :
      Integrable (responseDensity w O B X t) angleCell ∧
      traceEnergy w O B = 4*π*(4*π+a*t-f t) ∧
      (∫ q, responseDensity w O B X t q ∂angleCell) ≤
        (1+t*M)*(4*π*(4*π+a*t-f t)) - t^2*(-4*π*b) := by
    obtain ⟨ie,e⟩ := o.1.energy seed cw.continuous dk iw o.2
    obtain ⟨ir,r⟩ := test.response_bound cw.continuous wp cb bd seed x hx.1.continuous
      (fun q => (dot q).1) o.1 ie o.2 pt.le
    rw [e,iX] at r
    exact ⟨ir,e,r⟩
  refine ⟨w,X,δ,a,pδ,cw,hx,fun q => ⟨(d q).1,dk q,(dot q).1⟩,?_,?_⟩
  · intro t O o pt
    exact ⟨(step t O o pt).1,(step t O o pt).2.1⟩
  · intro Z hz
    exact response_limit (M := M) wp lim (fun t pt => (step t _ (hz t pt) pt).2.2)

end PlasmaLean.Circular.Construction.Flow
