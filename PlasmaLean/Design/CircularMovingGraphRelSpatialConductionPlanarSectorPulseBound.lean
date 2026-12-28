/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorFirst

/-! # A quadratic envelope for the gauge correction over the full pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}


variable {amp scale budget : ℕ → ℝ} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}


open Forms Vacuum Design.RationalStellarator Rotation
open scoped NNReal
open PhaseData Fields.QSRank CurvedFace CoilControl.SmoothBoundary
variable {ρ : ℝ} {A B J : Space → Space}

/-- For every fixed device and preparation, one coefficient works for
all normalized angular profiles. Dilation and small launch perturbation
are chosen only after the profile and the additive error are fixed. -/
theorem Prepared.absolute_cost (prep : Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α) :
    ∃ S ≥ (0:ℝ), ∀ {K : ℝ}, 0 ≤ K →
      (∀ q ∈ angularBox, |normalFlux w.Ψ w.i q| ≤ K) →
      (∀ q ∈ angularBox, |normalFlux w.Ψ w.o q| ≤ K) →
      ∀ (m : BodyMask w) {ρ : ℝ} (p : SectorProfile ρ) (θ : ℝ) (a : MeridionalForm w),
      ∀ δ > (0:ℝ), ∃ η > (0:ℝ), ∀ᶠ Λ : ℝ in atTop,
      ∀ tol, |tol| ≤ η → ∀ C, ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
        (fun i s => α i/s^3) w.W C Λ tol,
        ∀ t ∈ Icc (0:ℝ) 10,
          (∫ z in Ioc 0 t, |volumeTest Λ (density r z) (m.correction p θ a)|) ≤
            S*K*t^2 + δ := by
  obtain ⟨S,pS,h⟩ := prep.first_second
  let U := densityCap ε par N L * (52*(2*π))
  refine ⟨max S U,pS.trans (le_max_left _ _),?_⟩
  intro K pk fi fo m ρ p θ a δ pd
  obtain ⟨η,pe,b⟩ := h fi fo m p θ a δ pd
  refine ⟨η,pe,?_⟩
  have d := densityCap_nonneg ε par N L
  have q := m.correction_bound p θ a d fi fo (by positivity : 0 < δ/10)
  filter_upwards [b,q] with Λ e l tol u C r t ht
  rcases le_total t 1 with lo|lo
  · apply (e tol u C r t ⟨ht.1,lo⟩).le.trans
    exact add_le_add_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) pk)
        (sq_nonneg _)) _
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (by finiteness)
    (C:=densityCap ε par N L*K*(52*(2*π))+δ/10) ?_).trans ?_
  · intro s hs
    rw [Real.norm_eq_abs,abs_abs]
    exact (l _ (density_at r s) (density_le r s)
      (density_off r ⟨hs.1.le,hs.2.trans ht.2⟩)).le
  rw [Real.volume_real_Ioc,sub_zero,max_eq_left ht.1,
    show densityCap ε par N L*K*(52*(2*π)) = U*K by unfold U; ring,add_mul]
  have pu : 0 ≤ U := by unfold U; positivity
  have t2 : t ≤ t^2 := by nlinarith
  exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) pk) t2 ht.1
    (mul_nonneg (pu.trans (le_max_right _ _)) pk)) (by nlinarith [ht.2])

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
