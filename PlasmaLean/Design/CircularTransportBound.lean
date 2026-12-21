/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTransportCancel
public import PlasmaLean.Design.CircularTransportScale

/-! # Quadratic size of the uncancelled linear terms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace Scale
variable (p : Scale)

def K := C p.γ p.M p.m
def residual := 3*p.K*p.e^2/p.σ^12

theorem product_le :
    (p.e/p.σ)*p.value p.second + p.e*(p.slope p.first+p.beta) ≤ p.residual := by
  have hd := p.hs
  have he := p.he
  have ck : 0 < p.K := p.C_pos
  have mono : p.K*p.e/p.σ^6 ≤ p.K*p.e/p.σ^12 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_of_le_one hd.le p.hu (by norm_num))
  calc
    _ ≤ (p.e/p.σ)*(p.K*p.e/p.σ^11) + p.e*(p.K*p.e/p.σ^12+p.K*p.e/p.σ^12) :=
      add_le_add (mul_le_mul_of_nonneg_left p.value_second_le (by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add (p.slope_first_le.trans mono)
          (p.beta_le.trans mono)) he)
    _ = _ := by unfold residual; field_simp; ring

end Scale

theorem Matches.linear_bound {p : Scale} {b : Sources} {j : Angles → JetData}
    (h : Matches p b j) {z : Angles} (hz : z ∈ strip (p.s-p.σ-p.σ)) :
    let d := b.step p.ω z
    ‖(j z).E + (j z).dE d‖ ≤ p.residual ∧ ‖(j z).R + (j z).dR d‖ ≤ p.residual := by
  have mid := smaller (sub_le_self _ p.hs.le) hz
  have wide := smaller (sub_le_self _ p.hs.le) mid
  have part {f : Angular} (hf : StripFunction p.s p.e f) :
      ‖fderiv ℂ f z (1,0)‖ ≤ p.e/p.σ := by
    have step := ContinuousLinearMap.le_of_opNorm_le _ (cauchy_strip p.he p.hs hf z mid)
      ((1,0) : Angles)
    simpa [Prod.norm_def] using step
  have times {v : ℂ} (a : ‖v‖ ≤ p.e/p.σ) :
      ‖v*(b.step p.ω z).ξ‖ ≤ (p.e/p.σ)*p.value p.second := by
    exact (norm_mul_le _ _).trans (mul_le_mul a (h.valid.winding.1.bound z hz)
      (norm_nonneg _) (div_nonneg p.he p.hs.le))
  have other := mul_nonneg p.he (add_nonneg (p.slope_nn p.first_nn) p.beta_nn)
  obtain ⟨e,r⟩ := h.cancel hz
  dsimp only
  rw [e,r,h.Ea z wide,h.Ra z wide]
  refine ⟨(norm_add_le _ _).trans ((add_le_add (times (part h.valid.E)) ?_).trans p.product_le),
    (times (part h.R)).trans ((le_add_of_nonneg_right other).trans p.product_le)⟩
  exact (norm_mul_le _ _).trans (mul_le_mul (h.valid.T.bound z wide)
    ((norm_add_le _ _).trans (add_le_add (h.valid.va.bound z mid) h.valid.beta))
    (norm_nonneg _) p.he)

end PlasmaLean.Circular.CoilControl.Newton
