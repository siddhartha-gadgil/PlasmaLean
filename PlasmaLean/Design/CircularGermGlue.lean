/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermPatch
public import PlasmaLean.Design.CircularGermUnique

/-! # Gluing by uniqueness and preserving all real translation periods -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric

variable {h : Label} {z : Angles}

theorem Continues.unique {c d : ℂ} (p : Continues h z c) (q : Continues h z d) :
    c = d := by
  obtain ⟨x,r,F,g,hz,rfl⟩ := p
  obtain ⟨y,s,G,k,hy,rfl⟩ := q
  exact ball_unique g.hol k.hol (fun a u v => (g.eq a u).trans (k.eq a v).symm) hz hy

theorem Continues.value {c : ℂ} (p : Continues h z c) : complexify h z = c := by
  have e : ∃ d, Continues h z d := ⟨c,p⟩
  rw [complexify,dite_eq_left e]
  exact Continues.unique e.choose_spec p

theorem complexify_period {a : ℝ × ℝ} (per : ∀ x, h (x+a) = h x) (z : Angles) :
    complexify h (z+embedPoint a) = complexify h z := by
  classical
  by_cases e : ∃ c, Continues h z c
  · exact (e.choose_spec.shift per).value.trans e.choose_spec.value.symm
  have no : ¬∃ c, Continues h (z+embedPoint a) c := by
    rintro ⟨c,hc⟩
    have neg : ∀ x, h (x+ -a) = h x := fun x => by simpa using (per (x+ -a)).symm
    have eq : embedPoint (-a) = -embedPoint a := by ext <;> simp [embedPoint]
    exact e ⟨c,by simpa [eq] using hc.shift neg⟩
  rw [complexify,dite_eq_right no,complexify,dite_eq_right e]

theorem Patch.agree {x : ℝ × ℝ} {r : ℝ} {F : Angular} (p : Patch h x r F) :
    EqOn (complexify h) F (ball (embedPoint x) r) := by
  intro w hw
  exact Continues.value (h := h) (z := w) (c := F w) ⟨x,r,F,p,hw,rfl⟩

theorem Patch.holomorphic {x : ℝ × ℝ} {r : ℝ} {F : Angular} (p : Patch h x r F)
    (hr : 0 < r) : ∀ᶠ w in 𝓝 (embedPoint x), DifferentiableAt ℂ (complexify h) w := by
  filter_upwards [ball_mem_nhds (embedPoint x) hr] with w hw
  exact (p.hol w hw).congr_of_eventuallyEq
    ((isOpen_ball.eventually_mem hw).mono fun _ hy => p.agree hy)

end PlasmaLean.Circular.CoilControl.Newton
