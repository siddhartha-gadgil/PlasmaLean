/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyCommonEdge

/-! # Gluing measurable field representatives from countably many observation balls -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Common
open Column Column.Sheet Column.Change.Wedge Rotate Rel.Kernel.Local.Reaction
open Transport

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (c : Coordinates) (r : Realization T e M P D Z L d par angle H l r₀)
    {S B t C R ρ : ℝ} {U : Spacetime → Values} {A : Set Space}
    {g W : SpaceSlots} {b : Space} {m : Fin 6 → Remove.Domain → ℝ} {f : Cone.Box}
    {Y : Space → MaxwellGroup.Fiber} {H₀ : Space → Space}

theorem overlap {U' : Spacetime → Values} {b' : Space} {ρ' : ℝ}
    (m : Measurable U) (n : Measurable U')
    (u : Lab.FieldOn T L e g Y H₀ b ρ U)
    (v : Lab.FieldOn T L e g Y H₀ b' ρ' U') :
    ∀ᵐ y : Spacetime, y.fst ∈ Ioo 0 T → y.snd ∈ ball b ρ → y.snd ∈ ball b' ρ' →
      U y = U' y := by
  obtain ⟨V,J,d,r⟩ := v
  have a := u.compatible d le_rfl
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at a
  let A := Ioo (0:ℝ) T ×ˢ (ball b ρ ∩ ball b' ρ')
  have k : MeasurableSet A := measurableSet_Ioo.prod (measurableSet_ball.inter measurableSet_ball)
  let f := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm
  have j : MeasurableSet {z : ℝ × Space | z ∈ A → U (f z) = U' (f z)} := by
    convert k.compl.union (measurableSet_eq_fun (m.comp f.continuous.measurable)
      (n.comp f.continuous.measurable)) using 1
    ext x
    simp [imp_iff_not_or]
  have s : ∀ᵐ z : ℝ × Space, z ∈ A → U (f z) = U' (f z) := by
    rw [Measure.volume_eq_prod]
    apply (Measure.ae_prod_iff_ae_ae j).mpr
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp a,
      (ae_restrict_iff' measurableSet_Ioo).mp r] with t ht hr
    by_cases h : t ∈ Ioo 0 T
    · filter_upwards [ht h,(ae_restrict_iff' measurableSet_ball).mp (hr h)] with x k l e
      exact (k e.2.1 e.2.2).trans (l e.2.2).symm
    exact ae_of_all _ fun _ e => (h e.1).elim
  filter_upwards [(WithLp.volume_preserving_ofLp ℝ Space).quasiMeasurePreserving.ae s]
    with y hy t m l
  exact hy ⟨t,m,l⟩

theorem glue
    (cover : ∀ n : ℕ, ∃ E, Measurable E ∧ Lab.FieldOn T L e g Y H₀ 0 n E) :
    ∃ E : Spacetime → Values, Measurable E ∧ ∀ {b : Space} {ρ : ℝ} {U : Spacetime → Values},
      Measurable U → Lab.FieldOn T L e g Y H₀ b ρ U →
        E =ᵐ[volume.restrict (window T b ρ)] U := by
  choose V m v using cover
  let p := fun (n : ℕ) (x : Spacetime) => ‖x.snd‖ < (n:ℝ)
  have d (x) : ∃ n, p n x := exists_nat_gt _
  refine ⟨fun x => V (Nat.find (d x)) x,Measurable.find m (fun n =>
    measurableSet_lt (WithLp.continuous_snd ..).norm.measurable measurable_const) d,?_⟩
  intro b ρ U h u
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr fun n => overlap (m n) h (v n) u),
    ae_restrict_mem window_meas] with y a w
  exact a _ w.1 (mem_ball_zero_iff.mpr (Nat.find_spec (d y))) w.2

end Common

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
