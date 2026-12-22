/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPairingEnergy

/-! # An arbitrarily small displacement estimate after fixing the outer sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem ClockFace.light (o : ClockFace) {L ε : ℝ} (pl : 0 < L) (pe : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ (σ : Plane → ℂ) (E r : ℝ), 0 ≤ E → 0 < r → r < d →
      o.Pairings σ L E 0 r → o.mass σ ≤ ε*E := by
  have c : 0 < 32*L := by positivity
  obtain ⟨A,pa,a⟩ := o.spectral c
  obtain ⟨S,η,pη,thin⟩ := thin_modes o.irr pa pe
  obtain ⟨d,pd,low⟩ := o.small_modes c pη S
  refine ⟨d,pd,?_⟩
  intro σ E r he pr rd data
  obtain ⟨pm,T,h,_⟩ := ClockFace.density (ClockFace.pairings data pl he le_rfl pr)
  have small := low T E (o.mass σ) 0 r pr rd he le_rfl h
  obtain ⟨s,x,y,m,b⟩ := a T E (o.mass σ) 0 r _ S he pm le_rfl pr h.1 small
  rw [zero_div,add_zero] at x y m b
  exact (thin _ _ _ he s x y m b).1

theorem separate_costs (i : ClockFace) {C J : ℝ} (pc : 0 < C) (pj : 0 < J) :
    ∃ d : ℝ, 0 < d ∧
    ∀ (o : ClockFace) (L h A : ℝ), 0 < L → 0 < h → h < d → 0 < A →
    ∃ e K : ℝ, 0 < e ∧ 0 < K ∧
    ∀ (ρ σ : Plane → ℂ) (r E W P : ℝ), 0 < r → r < e → 0 ≤ E → 0 ≤ P →
    o.Pairings σ L E 0 r → i.Pairings ρ C E (o.mass σ) h →
    E + P - J*i.mass ρ - A*o.mass σ ≤ W →
    E/2 + P ≤ W ∧
      halfCost (i.coefficients ρ) + halfCost (o.coefficients σ) ≤ K*W := by
  obtain ⟨d,pd,get⟩ := pairing_energy i pc (show 0 < 2*J by positivity)
  refine ⟨d,pd,?_⟩
  intro o L h A pl ph hd pa
  obtain ⟨e,K,pe,pk,go⟩ := get o L h pl ph hd
  obtain ⟨s,ps,bound⟩ := o.light pl (show 0 < 1/(4*A) by positivity)
  refine ⟨min e s,2*K,lt_min pe ps,by positivity,?_⟩
  intro ρ σ r E W P pr re hE hP out inside lower
  have pf := (ClockFace.density (ClockFace.pairings out pl hE le_rfl pr)).1
  have b := bound σ E r hE pr (lt_min_iff.mp re).2 out
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity : 0 < 4*A)] at b
  obtain ⟨p,cost⟩ := go ρ σ r E (E+P-2*J*(i.mass ρ+o.mass σ)) P pr
    (lt_min_iff.mp re).1 hE hP out inside le_rfl
  exact ⟨by linarith [mul_nonneg pj.le pf],cost.trans (by
    rw [mul_assoc 2 K W, mul_left_comm 2 K W]
    apply mul_le_mul_of_nonneg_left _ pk.le
    linarith [mul_nonneg pj.le pf])⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
