/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnFrontIntegral

/-! # A common quadratic strip estimate on every regularization scale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

namespace Front
open Flight Flight.Species

variable {k σ η T R U ε B A M Z : ℝ} {ρ : Space → ℝ}
    {G : Phase → Space} {D : Phase → ℝ} {i : Fin 6}

/-- Data for either of the radial exterior sectors. No agreement at the
remote launch cuts is used. -/
structure Data (T R A M B Z σ : ℝ) (i : Fin 6) (G : Phase → Space) (D : Phase → ℝ) :
    Prop where
  time : 0 ≤ T
  radius : 0 ≤ R
  launch : 0 ≤ A
  residual : 0 ≤ M
  force : 0 ≤ B
  clear : 2*T < Z
  sign : |σ| = 1
  meas : AEStronglyMeasurable D (region T R)
  bound : ∀ᵐ y ∂region T R, ‖G y‖ ≤ B
  pos : ∀ᵐ y ∂region T R, 0 ≤ D y
  exterior : ∀ᵐ y ∂region T R, y.1.1 < σ*y.1.2 → σ*y.1.2 < Z-y.1.1 → D y = 0
  law : Kato T R A M i G D

variable (a : Data T R A M B Z σ i G D)

include a in
theorem Data.small_strip (pk : 0 ≤ k) (n : 0 ≤ U) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ ρ, Weight R ε U ρ →
        ∀ η : ℝ, 0 < η → η ≤ c*ε →
          Integrable (band k σ η ρ D) (region T R) ∧
          (∫ y, band k σ η ρ D y ∂region T R) ≤ C*η^2 := by
  obtain ⟨δ,d,v⟩ := gap i R
  have b := a.force
  have l := sub_pos.mpr a.clear
  let c := min (δ/(2*(1+2*B))) ((Z-2*T)/(2*(k+1)))
  have cp : 0 < c := by unfold c; positivity
  have cn : 0 ≤ constant T A M U k δ := by
    have := a.launch
    have := a.residual
    have := a.time
    have := cost_pos pk
    unfold constant
    positivity
  refine ⟨c,_,cp,cn,fun ε e j ρ w η p h =>
    a.law.estimate a.time a.launch a.residual pk a.sign p d e w ?_ v a.meas a.bound a.pos ?_⟩
  · have m : η ≤ δ/(2*(1+2*B))*ε :=
      h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) e.le)
    field_simp at m ⊢
    linarith [mul_le_mul_of_nonneg_right j p.le]
  have u : η ≤ (Z-2*T)/(2*(k+1)) :=
    (h.trans (mul_le_of_le_one_right cp.le j)).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at u
  have t : ∀ᵐ y ∂region T R, y.1.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (Line.slab_interior T)
  filter_upwards [t,a.exterior] with y ht ho h₁ h₂
  exact ho (by linarith) (by linarith [ht.2,a.clear])

/-- The estimate (6) with a single choice of constants for every scale ε. -/
theorem Data.inverse_strip (a : Data T R A M B Z σ i G D) (pk : 0 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ η : ℝ, 0 < η → η ≤ c*ε →
        let f := band k σ η (fun p => w ε ‖p‖) D
        Integrable f (region T R) ∧ (∫ y, f y ∂region T R) ≤ C*η^2 := by
  obtain ⟨c,C,hc,hC,h⟩ := a.small_strip pk (mul_nonneg surface_nonneg a.radius)
  exact ⟨c,C,hc,hC,fun ε e j => h ε e j _ (inverse_weight a.radius e)⟩

/-- The unweighted estimate, applicable also without scattering. -/
theorem Data.unit_strip (a : Data T R A M B Z σ i G D) (pk : 0 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ η : ℝ, 0 < η → η ≤ c →
      let f := band k σ η (fun _ => 1) D
      Integrable f (region T R) ∧ (∫ y, f y ∂region T R) ≤ C*η^2 := by
  obtain ⟨c,C,hc,hC,h⟩ := a.small_strip pk
    (show 0 ≤ volume.real (ball (0:Space) R) by positivity)
  exact ⟨c,C,hc,hC,fun η p s => h 1 zero_lt_one le_rfl _ (unit_weight R) η p
    (by rwa [mul_one])⟩

end Front
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
