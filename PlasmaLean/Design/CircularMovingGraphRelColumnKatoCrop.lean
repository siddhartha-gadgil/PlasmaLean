/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoRegion

/-! # Removing the fixed-width errors in the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {T R U B : ℝ} {φ : ℝ × ℝ → ℝ} {ρ : Space → ℝ}

def cropped (B : ℝ) (φ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) := φ y * Radial.scaled B y.2
def capped (U : ℝ) (ρ : Space → ℝ) (x : Space) := ρ x * Radial.scaled U ‖x‖

theorem cropped_smooth (B : ℝ) (p : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (cropped B φ) := p.mul (((Radial.smooth B).of_le (by simp)).comp contDiff_snd)

theorem capped_smooth (u : 0 < U) (c : ContDiff ℝ 1 ρ) :
    ContDiff ℝ 1 (capped U ρ) :=
  by
    have v : ContDiff ℝ 1 (fun x : Space => Radial.scaled U ‖x‖) := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases h : x = 0
      · apply (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq
        filter_upwards [continuous_norm.continuousAt.eventually
          (gt_mem_nhds (show ‖x‖ < U by simpa [h] using u))] with y l
        exact Radial.one u (by rw [abs_norm]; exact le_of_lt l)
      exact ((Radial.smooth U).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffAt.comp x
        (contDiffAt_id.norm ℝ h)
    exact c.mul v

theorem cropped_eq (p : 0 < B) (off : ∀ t ∈ Icc 0 T, ∀ z, B < |z| → φ (t,z) = 0)
    (x : ℝ × ℝ) (h : x.1 ∈ Icc 0 T) : cropped B φ x = φ x := by
  by_cases a : |x.2| ≤ B
  · simp [cropped,Radial.one p a]
  simp [cropped,off _ h _ (not_le.mp a)]

theorem cropped_probe (p : 0 < B) (u : 0 < U) (c : ContDiff ℝ 1 φ)
    (m : ContDiff ℝ 1 ρ) (v : ∀ x, 0 ≤ φ x) (n : ∀ x, 0 ≤ ρ x)
    (s : ∀ x y, ‖x‖ = ‖y‖ → ρ x = ρ y) :
    ∃ K, Probe T K (tensor (cropped B φ) (capped U ρ)) := by
  obtain ⟨K,k,_⟩ := probe_tensor (T:=T) (b:=0) (Z:=2*B) (L:=2*U)
    (cropped_smooth B c) (fun y => mul_nonneg (v y) (Radial.range_scaled _ _).1)
    (fun t z h => by simp [cropped,Radial.zero p h.le])
    (capped_smooth u m) (fun x => mul_nonneg (n x) (Radial.range_scaled _ _).1)
    (fun x y e => by simp [capped,e,s x y e])
    (fun y l => False.elim (by linarith [norm_nonneg y]))
    (fun y l => by simp [capped,Radial.zero u (t:=‖y‖) (by rw [abs_norm]; exact l.le)])
  exact ⟨K,k⟩

theorem capped_off (u : 0 < U) (p : 2*U ≤ R) (x : Space)
    (l : x ∉ ball (0:Space) R) : capped U ρ x = 0 := by
  have k := (not_lt.mp (mt mem_ball_zero_iff.mpr l))
  simp [capped,Radial.zero u (t:=‖x‖) (by rw [abs_norm]; exact p.trans k)]

theorem cropped_le (u : 0 < U) (p : 2*U ≤ R) (v : ∀ x, 0 ≤ φ x) (n : ∀ x, 0 ≤ ρ x)
    (t : ℝ) (x : Y) :
    tensor (cropped B φ) (capped U ρ) t x ≤ φ (t,x.1) * (ball (0:Space) R).indicator ρ x.2 := by
  by_cases l : x.2 ∈ ball (0:Space) R
  · rw [indicator_of_mem l]
    exact mul_le_mul (mul_le_of_le_one_right (v _) (Radial.range_scaled _ _).2)
      (mul_le_of_le_one_right (n _) (Radial.range_scaled _ _).2)
      (mul_nonneg (n _) (Radial.range_scaled _ _).1) (v _)
  simp [tensor,indicator_of_notMem l,capped_off u p _ l]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
