/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoInventory

/-! # Removing the fixed-width errors in the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {R U σ : ℝ} {G : ℝ × Space → ℝ}


/-- A single pair of constants for both strip weights and all scales. -/
def Strips (T R σ : ℝ) (F : Front.Phase → ℝ) : Prop :=
  ∀ k : ℝ, 0 ≤ k → ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
  (∀ η : ℝ, 0 < η → η ≤ c →
    let f := Front.band k σ η (fun _ => 1) F
    Integrable f (Front.region T R) ∧ (∫ y, f y ∂Front.region T R) ≤ C*η^2) ∧
  (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ η : ℝ, 0 < η → η ≤ c*ε →
    let f := Front.band k σ η (fun p => w ε ‖p‖) F
    Integrable f (Front.region T R) ∧ (∫ y, f y ∂Front.region T R) ≤ C*η^2)

theorem strips {i : Fin 6} {A J B : ℝ} {F : Front.Phase → ℝ}
    (h : Front.Data T R A J B Z σ i (actual r i) F) : Strips T R σ F := by
  intro k pk
  obtain ⟨c,C,a,b,s⟩ := h.unit_strip pk
  obtain ⟨d,D,l,m,t⟩ := h.inverse_strip pk
  refine ⟨min c d,max C D,lt_min a l,le_max_of_le_left b,?_,?_⟩
  · intro η p q
    obtain ⟨i,h⟩ := s η p (q.trans (min_le_left _ _))
    exact ⟨i,h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
  intro ε e j η p q
  obtain ⟨i,h⟩ := t ε e j η p (q.trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) e.le))
  exact ⟨i,h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

/-- Realization-level strip data in the physical fields. -/
theorem data (i : Fin 6) {α : ℝ} (rate : ∀ s, 0 < s → angle i s = α/s^3)
    (pα : 0 ≤ α) (u : 0 < U) (wide : 2*U < R) (l₁ : L < U)
    (w : ContDiff ℝ 1 G) (v : ∀ t x y, ‖x‖ = ‖y‖ → G (t,x) = G (t,y))
    (zero : ∀ t ∈ Icc 0 T, ∀ p : Space, U ≤ ‖p‖ → G (t,p) = 0)
    (clear : 2*T < Z) (sign : |σ| = 1)
    (side : ∀ᵐ z ∂Planar.slab T, z.1 < σ*z.2 → σ*z.2 < Z-z.1 →
      ∀ᵐ p, cellsOf L (linePhase r.b r.g) z (i,p) = G (z.1,p)) :
    ∃ A J B : ℝ, Front.Data T R A J B Z σ i (actual r i) (rawD r i (reference G)) := by
  obtain ⟨A,J,a,j,k⟩ := exists_law r i rate pα u wide l₁ w v zero
  let b := D+drivenEnvelope e M P D T par
  let B := max 1 (‖charges e i‖ * (b+b))
  refine ⟨A,J,B,r.pt.le,by linarith,a,j,zero_le_one.trans (le_max_left _ _),clear,sign,
    (rawD_meas r i w.continuous).aestronglyMeasurable,?_,
    Eventually.of_forall fun _ => abs_nonneg _,sector r i w.continuous side R,physical_law r k⟩
  have m : ∀ᵐ y ∂Front.region T R, y.1.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (Line.slab_interior T)
  filter_upwards [actual_ae r i R,m] with y e₀ t
  rw [e₀]
  have h := Ioo_subset_Icc_self t
  exact (norm_snd_le (speciesFlow r i y.1.1 (y.1.2,y.2))).trans
    (velocity_bound e i (fun z => (signal_bound r _ h z).1)
      (fun z => (signal_bound r _ h z).2) _)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
