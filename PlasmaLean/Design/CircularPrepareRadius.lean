/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareData

/-! # Restricting the pressure disc without changing the angular estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

open Metric

def Plan.narrow (q : Plan) (δ : ℝ) (hd : 0 < δ) : Plan := {q with ρ := δ, disc := hd}

namespace Setup
variable {q : Plan}

def narrow (u : Setup q) (δ : ℝ) (hd : 0 < δ) (le : δ ≤ q.ρ) :
    Setup (q.narrow δ hd) where
  a := u.a
  H := u.H
  V := u.V
  seed := u.seed
  start := {
    smooth := fun t ht => u.start.smooth t (ball_subset_ball le ht)
    real := fun t ht => u.start.real t (ball_subset_ball le ht)
    period := u.start.period.mono (ball_subset_ball le)
    values := fun z hz => (u.start.values z hz).mono (ball_subset_ball le)
    potential := fun z hz => (u.start.potential z hz).mono (ball_subset_ball le) }
  J := fun t ht => u.J t (ball_subset_ball le ht)
  balanced := u.balanced

variable {u : Setup q}

theorem tube_of_narrow {δ : ℝ} {hd : 0 < δ} {le : δ ≤ q.ρ} {t : ℂ} {z : Angles}
    {v : State5} (h : (u.narrow δ hd le).tube t z v) : u.tube t z v :=
  ⟨ball_subset_ball le h.1,h.2⟩

theorem AnalyticField.narrow {F : Field} (h : u.AnalyticField F)
    (δ : ℝ) (hd : 0 < δ) (le : δ ≤ q.ρ) : (u.narrow δ hd le).AnalyticField F where
  hol := fun t z v a => h.hol t z v (tube_of_narrow a)
  xa := h.xa
  xu := h.xu
  real := fun t x y v a => h.real t x y v (tube_of_narrow a)

theorem Tube.narrow {ω : ℝ} (h : u.Tube ω) (δ : ℝ) (hd : 0 < δ) (le : δ ≤ q.ρ) :
    (u.narrow δ hd le).Tube ω where
  H := h.H.narrow δ hd le
  V := h.V.narrow δ hd le
  Q := h.Q.narrow δ hd le
  ind := h.ind
  diff := fun t z v a => h.diff t z v (tube_of_narrow a)
  bounds := fun t z v a => h.bounds t z v (tube_of_narrow a)
  lower := fun t x y v a => h.lower t x y v (tube_of_narrow a)
  localBound := fun t z v a => h.localBound t z v (tube_of_narrow a)

end Setup
end PlasmaLean.Circular.CoilControl.Newton
