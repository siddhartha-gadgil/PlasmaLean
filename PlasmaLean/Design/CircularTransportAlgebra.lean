/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularModeCohomology

/-! # Algebra of bounded periodic functions on an angular strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

abbrev Angular := Angles → ℂ

def RealTrace (f : Angular) := ∀ x y : ℝ, (f (x,y)).im = 0

namespace StripFunction
variable {s r A B : ℝ} {f g : Angular}

theorem trace (h : StripFunction s A f) (hs : 0 < s) :
    Continuous (fun p : ℝ × ℝ => f (p.1,p.2)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (h.hol (p.1,p.2) (by simp [strip,hs])).continuousAt.comp
    (f := fun q : ℝ × ℝ => ((q.1:ℂ),(q.2:ℂ))) (by fun_prop)

theorem restrict (h : StripFunction s A f) (hr : r ≤ s) : StripFunction r A f := by
  have inc : strip r ⊆ strip s := fun _ hz => ⟨hz.1.trans_le hr,hz.2.trans_le hr⟩
  exact ⟨fun z hz => h.hol z (inc hz),fun z hz => h.bound z (inc hz),h.pa,h.pu⟩

theorem plus (h : StripFunction s A f) (k : StripFunction s B g) :
    StripFunction s (A+B) (fun z => f z + g z) :=
  ⟨fun z hz => (h.hol z hz).add (k.hol z hz),
   fun z hz => (norm_add_le _ _).trans (add_le_add (h.bound z hz) (k.bound z hz)),
   fun x y => by rw [h.pa,k.pa],fun x y => by rw [h.pu,k.pu]⟩

theorem times (h : StripFunction s A f) (k : StripFunction s B g) :
    StripFunction s (A*B) (fun z => f z * g z) :=
  ⟨fun z hz => (h.hol z hz).mul (k.hol z hz),
   fun z hz => (norm_mul_le _ _).trans (mul_le_mul (h.bound z hz) (k.bound z hz)
      (norm_nonneg _) ((norm_nonneg _).trans (h.bound z hz))),
   fun x y => by rw [h.pa,k.pa],fun x y => by rw [h.pu,k.pu]⟩

theorem scalar {c : ℂ} (bd : ‖c‖ ≤ A) : StripFunction s A (fun _ => c) :=
  ⟨fun _ _ => differentiableAt_const _,fun _ _ => bd,fun _ _ => rfl,fun _ _ => rfl⟩

theorem negative (h : StripFunction s A f) : StripFunction s A (fun z => -f z) :=
  ⟨fun z hz => (h.hol z hz).neg,fun z hz => by simpa using h.bound z hz,
    fun x y => by rw [h.pa],fun x y => by rw [h.pu]⟩

end StripFunction

end PlasmaLean.Circular.CoilControl.Newton
