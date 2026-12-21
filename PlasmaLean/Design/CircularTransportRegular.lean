/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTransportBound
public import PlasmaLean.Design.CircularTransportStep

/-! # Control of label derivatives and momentum on the narrower strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

structure Regular (p : Scale) (b : Sources) (j : Angles → JetData) (L : ℝ)
    : Prop extends Matches p b j where
  pos : 0 ≤ L
  J : StripFunction p.s L (fun z => (j z).J)
  P : StripFunction p.s L (fun z => (j z).P)
  Ja : ∀ z ∈ strip p.s, (j z).Ja = fderiv ℂ (fun w => (j w).J) z (1,0)
  Ju : ∀ z ∈ strip p.s, (j z).Ju = fderiv ℂ (fun w => (j w).J) z (0,1)
  Pa : ∀ z ∈ strip p.s, (j z).Pa = fderiv ℂ (fun w => (j w).P) z (1,0)
  Pu : ∀ z ∈ strip p.s, (j z).Pu = fderiv ℂ (fun w => (j w).P) z (0,1)

namespace Regular
variable {p : Scale} {b : Sources} {j : Angles → JetData} {L : ℝ}
  (h : Regular p b j L)
include h

theorem factor {z : Angles} (hz : z ∈ strip (p.s-p.σ-p.σ)) {f : Angular}
    (hf : StripFunction p.s L f) (u : Angles) (hu : ‖u‖ = 1) :
    ‖fderiv ℂ f z u * (b.step p.ω z).ξ‖ ≤ L*size p := by
  have bd := cauchy_strip h.pos p.hs hf z (smaller (sub_le_self _ p.hs.le) hz)
  have a := ContinuousLinearMap.le_of_opNorm_le _ bd u
  rw [hu,mul_one] at a
  have x := (h.valid.winding.1.bound z hz).trans p.value_second_le
  refine (norm_mul_le _ _).trans ((mul_le_mul a x (norm_nonneg _)
    (div_nonneg h.pos p.hs.le)).trans ?_)
  unfold size
  apply le_of_eq
  have := p.hs
  field_simp

end Regular

end PlasmaLean.Circular.CoilControl.Newton
