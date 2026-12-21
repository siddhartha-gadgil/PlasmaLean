/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLiftModel

/-! # Constructing the real orbit and holomorphic periods -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric JetData
namespace Setup
variable {q : Plan} {u : Setup q} {g : Lift} {ω : ℝ} {n : ℕ}
  {w : Allowed q ω}

structure Sequence (u : Setup q) (w : Allowed q ω) (G : ℕ → Lift) : Prop where
  init : G 0 = u.seed
  st : ∀ i, u.Stage ω i (G i)
  up : ∀ i, ∃ d : u.Data (w.atStep i) (G i), G (i+1) = d.update

namespace Sequence
variable {G : ℕ → Lift} (h : u.Sequence w G)
include h

theorem disc (seed : ∀ t ∈ ball (0:ℂ) q.ρ, (u.seed t).b = 0) :
    Disc q.run.budget q.ρ (fun i t => (G i t).b) := by
  refine ⟨by rw [h.init]; exact seed,fun i => (h.st i).smooth.period,?_⟩
  intro i t ht
  obtain ⟨d,eq⟩ := h.up i
  rw [eq,dist_comm,dist_eq_norm]
  simp only [Data.update,Labels.advance,add_sub_cancel_left]
  have bd := (d.reg t ht).valid.beta
  exact bd.trans ((w.atStep i).beta_le.trans
    (((w.atStep i).to_size (by norm_num)).trans (w.size_le i)))

theorem orbit {H V : Ham} {m M t : ℝ} {U : Domain H V m M}
    (seed : slice (u.seed t).X = Prod.fst)
    (ht : (t:ℂ) ∈ ball (0:ℂ) q.ρ) (comp : u.Compatible t U) :
    Nonempty (Orbit q.run.budget U ω (fun i => (G i t).b.re)) := by
  obtain ⟨cx,cw⟩ := corrections h.st h.up ht
  have sm (i) := (h.st i).smooth.smooth t ht
  have bd (i) := (h.st i).restrict ht comp
  refine ⟨⟨fun i => slice (G i t).X,fun i => slice (G i t).W,fun i => (G i t).c.re,
    by rw [h.init]; exact seed,cx,cw,?_,?_,?_,?_,fun i z => (bd i z).1,
    fun i z => (bd i z).2.1,fun i z => (bd i z).2.2⟩⟩
  · intro i x y
    simpa [slice] using congrArg Complex.re ((sm i).xa x y)
  · intro i x y
    simpa [slice] using congrArg Complex.re ((sm i).xu x y)
  · intro i x y
    simpa [slice,Complex.mul_re] using congrArg Complex.re ((sm i).wa x y)
  · intro i x y
    simpa [slice,Complex.mul_re] using congrArg Complex.re ((sm i).wu x y)

end Sequence
end Setup

end PlasmaLean.Circular.CoilControl.Newton
