/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnSpreadGaussian

/-! # Daughter moments in the retained launch law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff


open PlasmaLean.Circular.Construction.Flow.Persist.Burn
variable {d t T a n : ℝ} {k : ℝ → ℝ}

variable {X : Type} [MeasurableSpace X] {ρ : Measure X} {w E K : X → ℝ}
  {m β c : ℝ}

/-- Centering at 48 instead of the exact event mean makes the relative
variance estimate immediate from the accepted interval. -/
theorem EnergyTable.spread (p : EnergyTable ρ w E K T m)
    (hT : T ∈ Icc 15 15.01) (pm : 0 ≤ m) (hb : β ∈ Icc 0 0.20133)
    (hc : c ∈ Icc 0 0.802) :
    let f := fun z => w z*(β*E z+c*K z)
    let g := fun z => w z*(β*E z+c*K z-(β*48+c*(3*T/2)))^2
    Integrable f ρ ∧ (∫ z, f z ∂ρ) ≤ m*27.83 ∧ Integrable g ρ ∧
      (∫ z, g z ∂ρ) ≤ m*299.9 := by
  intro f g
  have ef : f = fun z => β*(w z*E z)+c*(w z*K z) := by funext z; unfold f; ring
  have eg : g = fun z => β^2*(w z*(E z-48)^2) + c^2*(w z*(K z-3*T/2)^2) +
      (2*β*c)*(w z*(E z-48)*(K z-3*T/2)) := by funext z; unfold g; ring
  rw [ef,eg]
  have a := p.re.const_mul (β^2)
  have b := p.ce.const_mul (c^2)
  have l := p.mix.const_mul (2*β*c)
  refine ⟨(p.rel.const_mul _).add (p.center.const_mul _),?_,(a.add b).add l,?_⟩
  · rw [integral_add (p.rel.const_mul _) (p.center.const_mul _),integral_const_mul,
      integral_const_mul,p.second]
    have u := mul_le_mul hc.2 hT.2 (by linarith [hT.1]) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left p.first hb.1,
      mul_le_mul_of_nonneg_left hb.2 pm,mul_le_mul_of_nonneg_left u pm,pm]
  · erw [integral_add (a.add b) l,integral_add a b,integral_const_mul,integral_const_mul,
      integral_const_mul,p.cv,p.mixed]
    have u := mul_le_mul hc.2 hT.2 (by linarith [hT.1]) (by norm_num)
    have v : (c*T)^2 ≤ (0.802*15.01)^2 := by
      gcongr
      exact mul_nonneg hc.1 (by linarith [hT.1])
    have r : β^2 ≤ 0.20133^2 := pow_le_pow_left₀ hb.1 hb.2 2
    linarith only [mul_le_mul_of_nonneg_left p.rv (sq_nonneg β),
      mul_le_mul_of_nonneg_left r pm,mul_le_mul_of_nonneg_left v pm,pm]

/-- Passing from the uncut center to the actual mean only decreases the
weighted variance. The conclusion has exactly the normalization of R4. -/
theorem launch_excess_of_center [IsProbabilityMeasure ρ]
    {ξ : X → ℝ} (mw : Measurable w) (bw : ∀ z, w z ∈ Icc 0 16.9)
    (pw : 0 < ∫ z, w z ∂ρ) (mx : Measurable ξ) (bx : ∀ z, ξ z ∈ Icc 0 400)
    (mean : (∫ z, w z*(ξ z-β) ∂ρ) ≤ (∫ z, w z ∂ρ)*27.84)
    (pb : β ≤ 41.2)
    (var : (∫ z, w z*(ξ z-c)^2 ∂ρ) ≤ (∫ z, w z ∂ρ)*300) :
    ∃ m, LaunchExcess ρ w ξ m := by
  have iw : Integrable w ρ := .of_bound mw.aestronglyMeasurable 16.9
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (bw z).1]; exact (bw z).2)
  have ix := iw.mul_bdd mx.aestronglyMeasurable (c:=400)
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (bx z).1]; exact (bx z).2)
  have iy := iw.mul_bdd (mx.pow_const 2).aestronglyMeasurable (c:=400^2)
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (bx z).1 (bx z).2 2)
  let u := ∫ z, w z ∂ρ
  let m := (∫ z, w z*ξ z ∂ρ)/u
  have s : (∫ z, w z*ξ z ∂ρ) = u*m := (mul_div_cancel₀ _ pw.ne').symm
  have rule (b : ℝ) : (∫ z, w z*(ξ z-b) ∂ρ) = u*m-u*b := by
    simp_rw [mul_sub]
    rw [integral_sub ix (iw.mul_const _),integral_mul_const,s]
  have eu (b : ℝ) : Integrable (fun z => w z*(ξ z-b)^2) ρ ∧
      (∫ z, w z*(ξ z-b)^2 ∂ρ) = (∫ z, w z*ξ z^2 ∂ρ) - 2*b*(u*m) + b^2*u := by
    have e : (fun z => w z*(ξ z-b)^2) = fun z =>
        w z*ξ z^2 - 2*b*(w z*ξ z) + b^2*w z := by funext; ring
    rw [e]
    have l := iy.sub (ix.const_mul (2*b))
    refine ⟨l.add (iw.const_mul _),?_⟩
    erw [integral_add l (iw.const_mul _),integral_sub iy (ix.const_mul _),
      integral_const_mul,integral_const_mul,s]
  refine ⟨m,⟨div_nonneg (integral_nonneg fun z => mul_nonneg (bw z).1 (bx z).1) pw.le,?_⟩,
    bx,mx,by rw [rule,sub_self],?_⟩
  · rw [rule] at mean
    apply le_of_mul_le_mul_left _ (show 0 < u from pw)
    change u*m-u*β ≤ u*27.84 at mean
    linarith only [mean,mul_le_mul_of_nonneg_left pb (show 0 ≤ u from pw.le),show 0 < u from pw]
  · simp_rw [mul_sub]
    rw [integral_sub (eu m).1 (iw.mul_const _),integral_mul_const,(eu m).2]
    rw [(eu c).2] at var
    unfold u at *
    linarith only [var,mul_nonneg pw.le (sq_nonneg (m-c))]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
