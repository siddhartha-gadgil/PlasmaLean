/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTransportReal
public import PlasmaLean.Design.CircularTransportCauchy

/-! # Cancellation of the linearized pressure equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

theorem along (f : Angular) (z : Angles) (ω : ℝ) :
    fderiv ℂ f z (0,1) + (ω:ℂ)*fderiv ℂ f z (1,0) = fderiv ℂ f z ((ω:ℂ),1) := by
  have eq : ((ω:ℂ), (1:ℂ)) = ((0,1) : Angles) + (ω:ℂ) • ((1,0) : Angles) := by
    ext <;> simp
  rw [eq,map_add,map_smul,smul_eq_mul]

structure Matches (p : Scale) (b : Sources) (j : Angles → JetData) : Prop where
  valid : b.Valid p
  R : StripFunction p.s p.e (fun z => (j z).R)
  freq : ∀ z ∈ strip p.s, (j z).freq = p.ω
  nz : ∀ z ∈ strip p.s, (j z).J ≠ 0
  mix : ∀ z ∈ strip p.s, (j z).Wua = (j z).Pu*(j z).J + (j z).P*(j z).Ju
  E : ∀ z ∈ strip p.s, b.E z = (j z).E
  T : ∀ z ∈ strip p.s, b.T z = (j z).R / (j z).J
  Q : ∀ z ∈ strip p.s, b.Q z = (j z).Hpp / (j z).J^2
  Ea : ∀ z ∈ strip p.s, (j z).Ea = fderiv ℂ b.E z (1,0)
  Ra : ∀ z ∈ strip p.s, (j z).Ra = fderiv ℂ (fun w => (j w).R) z (1,0)

theorem smaller {r s : ℝ} {z : Angles} (le : r ≤ s) (hz : z ∈ strip r) : z ∈ strip s :=
  ⟨hz.1.trans_le le,hz.2.trans_le le⟩

namespace Matches
variable {p : Scale} {b : Sources} {j : Angles → JetData} (h : Matches p b j)

include h in
theorem cancel {z : Angles} (hz : z ∈ strip (p.s-p.σ-p.σ)) :
    let d := b.step p.ω z
    (j z).E + (j z).dE d = (j z).Ea*d.ξ + b.T z*(d.va+d.β) ∧
    (j z).R + (j z).dR d = (j z).Ra*d.ξ := by
  have mid := smaller (sub_le_self _ p.hs.le) hz
  have wide := smaller (sub_le_self _ p.hs.le) mid
  have v := (h.valid.energy.2.2.2 z mid).1
  have xi := (h.valid.winding.2.2.2 z hz).1
  dsimp only
  rw [h.T _ wide,div_mul_eq_mul_div]
  apply JetData.linear_residual _ _ (h.nz _ wide) (h.mix _ wide) (mean b.E)
  · rw [h.freq _ wide,← h.E _ wide]
    exact (along _ _ _).trans v
  · rw [h.freq _ wide]
    rfl
  · rw [h.freq _ wide]
    refine (along (b.xi p.ω) z p.ω).trans (xi.trans ?_)
    unfold Sources.second Sources.raw
    rw [h.T _ wide,h.Q _ wide]
    simp only [Sources.step]
    ring

end Matches

end PlasmaLean.Circular.CoilControl.Newton
