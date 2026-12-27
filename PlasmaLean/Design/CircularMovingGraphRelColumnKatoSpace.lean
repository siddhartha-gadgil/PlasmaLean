/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoPoint

/-! # Fixed-width convex tests for the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {χ U H ν J Q : Y → ℝ} {C : Fin 3 → Y → ℝ} {R A : ℝ}

theorem phi_one (p : 0 < R) : ContDiff ℝ 1 (phi R) := by
  rw [contDiff_iff_contDiffAt]
  exact fun d => ((phi_smooth p d).comp d (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)

theorem n_one (p : 0 < R) : ContDiff ℝ 1 (n R) := by
  rw [contDiff_iff_contDiffAt]
  exact fun d => ((n_smooth p d).comp d (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)

def cost (R : ℝ) (χ H Q ν : Y → ℝ) (V : Y → Y) (C : Fin 3 → Y → ℝ) (x : Y) :=
  χ x * (|Q x - fderiv ℝ H x (V x)| + R * ∑ j, (C j x)^2 / ν x)

theorem space (e : ℝ) (i : Fin 6) {E B : ℝ → Space}
    (m₁ : Measurable E) (m₂ : Measurable B)
    (b₁ : ∀ z, ‖E z‖ ≤ A) (b₂ : ∀ z, ‖B z‖ ≤ A)
    (c : ContDiff ℝ 1 χ) (k : HasCompactSupport χ) (s : SpinFree χ) (w : ∀ x, 0 ≤ χ x)
    (v : ContDiff ℝ 1 ν) (r : SpinFree ν) (pos : ∀ x, 0 ≤ ν x)
    (off : ∀ x, ν x = 0 → ∀ j, C j x = 0)
    (p : 0 < R) (u : ContDiff ℝ 2 U) (h : ContDiff ℝ 1 H) (t : SpinFree H)
    (g : ∀ j, ContDiff ℝ 1 (C j))
    (eq : ∀ x, χ x ≠ 0 → J x = ν x * angular U x -
      fderiv ℝ U x (velocityField e E B i x) + Q x + ∑ j, rotation j (C j) x)
    (ij : Integrable (fun x => χ x * (n R (U x-H x) * J x)))
    (iq : Integrable (cost R χ H Q ν (velocityField e E B i) C)) :
    (∫ x, χ x * (n R (U x-H x) * J x)) ≤
      (∫ x, phi R (U x-H x) * fderiv ℝ χ x (velocityField e E B i x)) +
        ∫ x, cost R χ H Q ν (velocityField e E B i) C x := by
  have a : ContDiff ℝ 1 U := u.of_le (by norm_num)
  obtain ⟨d₁,d₂,d₃⟩ := velocity_parts e i m₁ m₂ b₁ b₂ c ((phi_one p).comp (a.sub h)) (Or.inl k)
  obtain ⟨j₁,j₂⟩ := spin_null c k s ((n_one p).comp (a.sub h)) (flux_smooth u v g)
  have z := integral_mono ((ij.add (d₁.add d₂)).sub j₁) (d₂.add iq)
    (fun x => point (J:=J) (χ:=χ) (ν:=ν) (Q:=Q) (C:=C) p a h t x
      (velocityField e E B i x) (w x) (pos x) (off x) (fun hx => by
        rw [flux_sum u v r g,eq x hx]; ring))
  simp only [Pi.sub_apply,Pi.add_apply] at z
  erw [integral_sub (ij.add (d₁.add d₂)) j₁,integral_add ij (d₁.add d₂),
    integral_add d₁ d₂,d₃,j₂,neg_add_cancel,add_zero,sub_zero,integral_add d₂ iq] at z
  exact z

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
