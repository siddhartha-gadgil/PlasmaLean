/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermTorus
public import PlasmaLean.Design.CircularGermFrequency

/-! # Diophantine small tori and the pressure theorem at analytic regularity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

theorem retained_relabel {a γ : ℝ} (h : a ∈ PlasmaLean.Circular.CoilControl.retained γ 1)
    (k : ℤ) : (k:ℝ)-a ∈ PlasmaLean.Circular.CoilControl.retained γ 1 := by
  intro j hj m
  have b := h j hj (j*k-m)
  push_cast at b
  rw [← abs_neg,show -((j:ℝ)*(k-a)-m) = j*a-(j*k-m) by ring]
  exact b

variable {p : Poly}

theorem IrrationalTorus.pressure_drops {R z : ℝ → ℝ → ℝ} {ι γ : ℝ}
    (h : IrrationalTorus p R z ι) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (pg : 0 < γ) (lg : γ ≤ 1) (ha : ι ∈ PlasmaLean.Circular.CoilControl.retained (2*γ) 1) :
    PressureDrops (torusMap R z) (target p ∘ torusMap R z) ι γ := by
  obtain ⟨u⟩ := h.immersed ak
  exact u.selection pg lg ha

theorem small_diophantine_torus (F : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p)
    {τ : ℝ} (ht : τ ≠ 0) (rot : F.RotatingSections τ) {ε : ℝ} (he : 0 < ε) :
    ∃ (R z : ℝ → ℝ → ℝ) (ι γ : ℝ), IrrationalTorus p R z ι ∧
      (∀ x, torusRadius R z x ∈ Ioo 0 ε) ∧ 0 < γ ∧ γ ≤ 1 ∧
      ι ∈ PlasmaLean.Circular.CoilControl.retained (2*γ) 1 ∧
      (AnalyticOnNhd ℝ (torusMap R z) univ →
        PressureDrops (torusMap R z) (target p ∘ torusMap R z) ι γ) := by
  obtain ⟨R,z,ι,h,⟨s,r,k,hs,hf,eq⟩,rad⟩ := small_torus_shift F hh hp ht rot he
  obtain ⟨γ,pg,lg,raw⟩ := hf.retained_shift ht hs
  have ha : ι ∈ PlasmaLean.Circular.CoilControl.retained (2*γ) 1 := by
    rw [eq]
    exact retained_relabel raw k
  exact ⟨R,z,ι,γ,h,rad,pg,lg,ha,fun ak => h.pressure_drops ak pg lg ha⟩

end PlasmaLean.Circular.Construction.Flow
