/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLiftStage
public import PlasmaLean.Design.CircularLiftSmooth
public import PlasmaLean.Design.CircularLiftParameter

/-! # Local analytic hypotheses for one admissible pair of labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric JetData
namespace Setup
variable {q : Plan}

/-- Analytic data at the current labels. No corrected state is required. -/
structure Data (u : Setup q) (p : Scale) (g : Lift) where
  f : ℂ → Sources
  j : ℂ → Angles → JetData
  reg : ∀ t ∈ ball (0:ℂ) q.ρ, Regular p (f t) (j t) q.L
  family : Family p q.ρ f
  hol : JetHol q.ρ p.s j
  base : ∀ t ∈ ball (0:ℂ) q.ρ, ∀ z ∈ strip p.s, (g t).state z = (j t z).base
  real : ∀ t ∈ ball (0:ℂ) q.ρ, t.im = 0 →
    RealTrace (f t).E ∧ RealTrace (f t).T ∧ RealTrace (f t).Q ∧
    RealTrace (fun z => (j t z).J) ∧ RealTrace (fun z => (j t z).P)
  values : ∀ t ∈ ball (0:ℂ) q.ρ, ∀ z ∈ strip p.s,
    let k := j t z
    u.H t z (k.X,k.P) = k.H ∧ u.V t z (k.X,k.P) = k.Hp ∧
    HasFDerivAt (u.H t z) (gradient k.Hx k.Hp) (k.X,k.P) ∧
    HasFDerivAt (u.V t z) (gradient k.Hpx k.Hpp) (k.X,k.P)
  bounds : ∀ t ∈ ball (0:ℂ) q.ρ, ∀ z ∈ strip p.s,
    LocalBound (energy (u.H t z)) (j t z).base q.r q.B ∧
    LocalBound (winding (j t z).freq (u.V t z)) (j t z).base q.r q.B

namespace Data
variable {u : Setup q} {p : Scale} {g : Lift} (d : u.Data p g)

def update : Lift := fun t => (g t).advance p.ω (d.f t) (d.j t)

theorem smooth (h : OnDisc g q.ρ p.s) : OnDisc d.update q.ρ (p.s-p.σ-p.σ) := by
  obtain ⟨a,b⟩ := advance_hol h d.family d.hol d.reg d.base
  refine ⟨fun t ht => (h.smooth t ht).advance (d.reg t ht),?_,
    h.period.add d.family.beta,a,b⟩
  intro t ht rt
  obtain ⟨e,v,w,x,y⟩ := d.real t ht rt
  exact Labels.advance_real (h.real t ht rt) (d.reg t ht) e v w x y

end Data
end Setup

end PlasmaLean.Circular.CoilControl.Newton
