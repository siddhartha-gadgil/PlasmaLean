/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLiftLabels
public import PlasmaLean.Design.CircularTransportFamily


/-! # Pressure holomorphy of the corrected labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Metric

structure JetHol (ρ s : ℝ) (j : ℂ → Angles → JetData) : Prop where
  J : ∀ z ∈ strip s, DifferentiableOn ℂ (fun t => (j t z).J) (ball 0 ρ)
  P : ∀ z ∈ strip s, DifferentiableOn ℂ (fun t => (j t z).P) (ball 0 ρ)
  Ja : ∀ z ∈ strip s, DifferentiableOn ℂ (fun t => (j t z).Ja) (ball 0 ρ)
  Ju : ∀ z ∈ strip s, DifferentiableOn ℂ (fun t => (j t z).Ju) (ball 0 ρ)
  Pa : ∀ z ∈ strip s, DifferentiableOn ℂ (fun t => (j t z).Pa) (ball 0 ρ)
  Pu : ∀ z ∈ strip s, DifferentiableOn ℂ (fun t => (j t z).Pu) (ball 0 ρ)

theorem advance_hol {p : Scale} {g : Lift} {ρ L : ℝ} {j : ℂ → Angles → JetData}
    {f : ℂ → Sources} (hg : OnDisc g ρ p.s) (hf : Family p ρ f) (hj : JetHol ρ p.s j)
    (reg : ∀ t ∈ ball (0:ℂ) ρ, Regular p (f t) (j t) L)
    (base : ∀ t ∈ ball (0:ℂ) ρ, ∀ z ∈ strip p.s, (g t).state z = (j t z).base) :
    let G := fun t => (g t).advance p.ω (f t) (j t)
    (∀ z ∈ strip (p.s-p.σ-p.σ), DifferentiableOn ℂ (fun t => (G t).state z) (ball 0 ρ)) ∧
    ∀ z ∈ strip (p.s-p.σ-p.σ), DifferentiableOn ℂ (fun t => (G t).W z) (ball 0 ρ) := by
  intro G
  have mid {z : Angles} (hz : z ∈ strip (p.s-p.σ-p.σ)) : z ∈ strip (p.s-p.σ) :=
    smaller (sub_le_self _ p.hs.le) hz
  constructor
  · intro z hz
    have out := Family.outer (mid hz)
    have x := (hj.J z out).mul (hf.xi z hz)
    have xu := ((hj.Ju z out).mul (hf.xi z hz)).add
      ((hj.J z out).mul (hf.xi_deriv z hz (0,1)))
    have xa := ((hj.Ja z out).mul (hf.xi z hz)).add
      ((hj.J z out).mul (hf.xi_deriv z hz (1,0)))
    have wu := ((((hj.Pu z out).mul x).add ((hj.P z out).mul xu)).add
      (hf.v_deriv z (mid hz) (0,1))).add hf.kappa
    have wa := ((((hj.Pa z out).mul x).add ((hj.P z out).mul xa)).add
      (hf.v_deriv z (mid hz) (1,0))).add hf.beta
    have d : DifferentiableOn ℂ (fun t => (j t z).delta ((f t).step p.ω z)) (ball 0 ρ) :=
      x.prodMk (xu.prodMk (xa.prodMk (wu.prodMk wa)))
    apply ((hg.values z out).add d).congr
    intro t ht
    have smooth := hg.smooth t ht
    have dx := (smooth.x z out).differentiableAt (by norm_num)
    have dw := (smooth.w z out).differentiableAt (by norm_num)
    change (G t).state z = (g t).state z + (j t z).delta ((f t).step p.ω z)
    rw [base t ht z out]
    exact (reg t ht).read_update hz dx dw (base t ht z out)
  · intro z hz
    have out := Family.outer (mid hz)
    have a := ((hj.P z out).mul (hj.J z out)).mul (hf.xi z hz)
    exact ((((hg.potential z out).add a).add (hf.v z (mid hz))).add
      (hf.beta.mul_const z.1)).add (hf.kappa.mul_const z.2)

end PlasmaLean.Circular.CoilControl.Newton
