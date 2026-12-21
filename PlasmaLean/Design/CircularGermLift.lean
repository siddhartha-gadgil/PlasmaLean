/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermStrip

/-! # Constructing analytic labels by extending the periodic part of the potential -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Real Filter Topology

theorem analytic_lift {h : Label} {c : ℝ} (ha : AnalyticOnNhd ℝ h univ)
    (pa : ∀ x y, h (x+2*π,y) = h (x,y))
    (pu : ∀ x y, h (x,y+2*π) = h (x,y)+2*π*c)
    (extend : ∀ b : Label, AnalyticOnNhd ℝ b univ →
      (∀ x y, b (x+2*π,y) = b (x,y)) → (∀ x y, b (x,y+2*π) = b (x,y)) →
      ∃ F : Angular, (∀ z, F (embedPoint z) = (b z : ℂ)) ∧
        (∀ x y, F (x+2*π,y) = F (x,y)) ∧ (∀ x y, F (x,y+2*π) = F (x,y)) ∧
        ∀ z, ∀ᶠ w in 𝓝 (embedPoint z), DifferentiableAt ℂ F w) :
    ∃ l : Labels, ∃ s : ℝ, 0 < s ∧ l.Smooth s ∧ l.real ∧ l.X = Prod.fst ∧
      l.b = 0 ∧ ∀ z, l.W (embedPoint z) = (h z : ℂ) := by
  let b : Label := fun z => h z - z.2*c
  have ab : AnalyticOnNhd ℝ b univ :=
    fun z hz => (ha z hz).sub (analyticAt_snd.mul analyticAt_const)
  have ba (x y : ℝ) : b (x+2*π,y) = b (x,y) := by simp [b,pa]
  have bu (x y : ℝ) : b (x,y+2*π) = b (x,y) := by
    simp only [b,pu]
    ring
  obtain ⟨F,trace,fa,fu,hol⟩ := extend b ab ba bu
  obtain ⟨s,ps,sm⟩ := periodic_strip fa fu hol
  let l : Labels := ⟨Prod.fst,fun z => F z + z.2*c,0,c⟩
  have eq (z : ℝ × ℝ) : l.W (embedPoint z) = (h z : ℂ) := by
    change F (embedPoint z) + (z.2:ℂ)*c = _
    rw [trace]
    simp [b]
  refine ⟨l,s,ps,?_,?_,rfl,rfl,eq⟩
  · refine ⟨fun _ _ => contDiffAt_fst,fun z hz =>
      (sm z hz).add (contDiffAt_snd.mul contDiffAt_const),fun _ _ => rfl,fun _ _ => rfl,?_,?_⟩
    · intro x y
      simp [l,fa]
    · intro x y
      simp only [l,fu]
      ring
  · refine ⟨fun _ _ => rfl,?_⟩
    intro x y
    change (l.W (embedPoint (x,y))).im = 0
    rw [eq,Complex.ofReal_im]

end PlasmaLean.Circular.CoilControl.Newton
