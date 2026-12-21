/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLiftLabels
public import PlasmaLean.Design.CircularTransportReal

/-! # Angular regularity and reality of the corrected lift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

namespace Labels

variable {g : Labels} {p : Scale} {f : Sources} {j : Angles → JetData} {L : ℝ}

theorem Smooth.advance (hg : g.Smooth p.s) (h : Regular p f j L) :
    (g.advance p.ω f j).Smooth (p.s-p.σ-p.σ) := by
  have i := h.valid.winding.1
  have v := h.valid.energy.1
  constructor
  · intro z hz
    have mid : z ∈ strip (p.s-p.σ) := smaller (sub_le_self _ p.hs.le) hz
    have out : z ∈ strip p.s := smaller (sub_le_self _ p.hs.le) mid
    exact (hg.x z out).add ((h.J.second out).mul (i.second hz))
  · intro z hz
    have mid : z ∈ strip (p.s-p.σ) := smaller (sub_le_self _ p.hs.le) hz
    have out : z ∈ strip p.s := smaller (sub_le_self _ p.hs.le) mid
    have d := (hg.w z out).add (((h.P.second out).mul (h.J.second out)).mul (i.second hz))
    exact (((d.add (v.second mid)).add
      ((contDiffAt_const (c := f.beta p.ω)).mul contDiffAt_fst)).add
      ((contDiffAt_const (c := f.kappa p.ω)).mul contDiffAt_snd))
  · intro a u
    simp only [Labels.advance, updateX, hg.xa, i.pa, h.J.pa]
    ring
  · intro a u
    simp only [Labels.advance, updateX, hg.xu, i.pu, h.J.pu]
  · intro a u
    simp only [Labels.advance, updateW, hg.wa, i.pa, v.pa, h.J.pa, h.P.pa]
    ring
  · intro a u
    simp only [Labels.advance, updateW, hg.wu, i.pu, v.pu, h.J.pu, h.P.pu]
    ring

theorem advance_real (hg : g.real) (h : Regular p f j L)
    (e : RealTrace f.E) (t : RealTrace f.T) (q : RealTrace f.Q)
    (x : RealTrace (fun z => (j z).J)) (y : RealTrace (fun z => (j z).P)) :
    (g.advance p.ω f j).real := by
  obtain ⟨v,b,c,i⟩ := h.valid.reality e t q
  constructor
  · intro a u
    simp [advance, updateX, Complex.mul_im, hg.1 a u, x a u, i a u]
  · intro a u
    simp [advance, updateW, Complex.mul_im, hg.2 a u, x a u, y a u, i a u, v a u, b, c]

end Labels
end PlasmaLean.Circular.CoilControl.Newton
