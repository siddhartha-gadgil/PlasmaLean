/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTransportSecond
public import PlasmaLean.Design.CircularTransportCoeff
public import PlasmaLean.Design.CircularTransportParameter


/-! # Dependence of the two transport corrections on the pressure parameter -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

open Metric Filter

structure Family (p : Scale) (ρ : ℝ) (b : ℂ → Sources) : Prop where
  valid : ∀ t ∈ ball (0:ℂ) ρ, (b t).Valid p
  E : ∀ z ∈ strip p.s, DifferentiableOn ℂ (fun t => (b t).E z) (ball 0 ρ)
  T : ∀ z ∈ strip p.s, DifferentiableOn ℂ (fun t => (b t).T z) (ball 0 ρ)
  Q : ∀ z ∈ strip p.s, DifferentiableOn ℂ (fun t => (b t).Q z) (ball 0 ρ)

namespace Family

theorem coeff_strip {ρ s A : ℝ} {f : ℂ → Angular} (ps : 0 < s)
    (hf : ∀ t ∈ ball (0:ℂ) ρ, StripFunction s A (f t))
    (hol : ∀ z ∈ strip s, DifferentiableOn ℂ (fun t => f t z) (ball 0 ρ))
    (k : Mode) : DifferentiableOn ℂ (fun t => coeff2 (f t) k) (ball 0 ρ) :=
  coeff_parameter ps hf (fun x y => hol (x,y) (by simp [strip,ps])) k

theorem outer {p : Scale} {z : Angles} (hz : z ∈ strip (p.s-p.σ)) : z ∈ strip p.s :=
  ⟨hz.1.trans_le (sub_le_self _ p.hs.le),hz.2.trans_le (sub_le_self _ p.hs.le)⟩

variable {p : Scale} {ρ : ℝ} {b : ℂ → Sources} (h : Family p ρ b)
include h

theorem meanE : DifferentiableOn ℂ (fun t => mean (b t).E) (ball 0 ρ) :=
  coeff_strip p.pos (fun t ht => (h.valid t ht).E) h.E 0

theorem first (z : Angles) (hz : z ∈ strip p.s) :
    DifferentiableOn ℂ (fun t => (b t).first z) (ball 0 ρ) :=
  (h.E z hz).neg.add h.meanE

theorem first_coeff (k : Mode) :
    DifferentiableOn ℂ (fun t => coeff2 ((b t).first) k) (ball 0 ρ) :=
  coeff_strip p.pos (fun t ht => (h.valid t ht).first) h.first k

theorem v (z : Angles) (hz : z ∈ strip (p.s-p.σ)) :
    DifferentiableOn ℂ (fun t => (b t).v p.ω z) (ball 0 ρ) :=
  primitive_parameter p.hp p.hg p.hw p.first_nn p.hs p.hu p.mid
    (fun t ht => (h.valid t ht).first) h.first_coeff z hz

theorem v_deriv (z : Angles) (hz : z ∈ strip (p.s-p.σ)) (d : Angles) :
    DifferentiableOn ℂ (fun t => fderiv ℂ ((b t).v p.ω) z d) (ball 0 ρ) :=
  primitive_deriv_parameter p.hp p.hg p.hw p.first_nn p.hs p.hu p.mid
    (fun t ht => (h.valid t ht).first) h.first_coeff z hz d

theorem raw (z : Angles) (hz : z ∈ strip (p.s-p.σ)) :
    DifferentiableOn ℂ (fun t => (b t).raw p.ω z) (ball 0 ρ) :=
  (h.T z (outer hz)).add ((h.Q z (outer hz)).mul (h.v_deriv z hz (1,0)))

theorem beta : DifferentiableOn ℂ (fun t => (b t).beta p.ω) (ball 0 ρ) :=
  (coeff_strip (sub_pos.mpr p.mid) (fun t ht => (h.valid t ht).raw) h.raw 0).neg.div
    (coeff_strip p.pos (fun t ht => (h.valid t ht).Q) h.Q 0) (fun t ht => (h.valid t ht).ne)

theorem kappa : DifferentiableOn ℂ (fun t => (b t).kappa p.ω) (ball 0 ρ) :=
  h.meanE.neg.sub (h.beta.const_mul _)

theorem second (z : Angles) (hz : z ∈ strip (p.s-p.σ)) :
    DifferentiableOn ℂ (fun t => (b t).second p.ω z) (ball 0 ρ) :=
  (h.raw z hz).add (h.beta.mul (h.Q z (outer hz)))

theorem second_coeff (k : Mode) :
    DifferentiableOn ℂ (fun t => coeff2 ((b t).second p.ω) k) (ball 0 ρ) :=
  coeff_strip (sub_pos.mpr p.mid) (fun t ht => (h.valid t ht).second) h.second k

theorem xi (z : Angles) (hz : z ∈ strip (p.s-p.σ-p.σ)) :
    DifferentiableOn ℂ (fun t => (b t).xi p.ω z) (ball 0 ρ) :=
  primitive_parameter p.hp p.hg p.hw p.second_nn p.hs p.hu p.inner
    (fun t ht => (h.valid t ht).second) h.second_coeff z hz

theorem xi_deriv (z : Angles) (hz : z ∈ strip (p.s-p.σ-p.σ)) (d : Angles) :
    DifferentiableOn ℂ (fun t => fderiv ℂ ((b t).xi p.ω) z d) (ball 0 ρ) :=
  primitive_deriv_parameter p.hp p.hg p.hw p.second_nn p.hs p.hu p.inner
    (fun t ht => (h.valid t ht).second) h.second_coeff z hz d

end Family

end PlasmaLean.Circular.CoilControl.Newton
