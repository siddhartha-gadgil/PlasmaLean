/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLabSource

/-! # Compatibility of local field representatives in the kinetic equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Lab
open Column Rel.Kernel Rel.Kernel.Local.Reaction Rel.Transfer Sample Transport

variable {S T t L C R e r : ℝ} {g Q : SpaceSlots} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total}
    {a : ℕ → Space} {s : Sensors} {P : Parameters} {F : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {z : ℕ → ℕ} {d : Calibrated} {D : Set Space} {b : Space}
    {rate : Fin 6 → ℝ → ℝ} {U : Spacetime → Values} {ψ : ℝ × Space → ℝ}
    {j : Species.Momentum → ℝ} {χ : Space → ℝ} {init : Space → Cell}
    {H : Space → Space} {Y : Space → MaxwellGroup.Fiber} {G : Species.Phase → ℝ}
    {V : MaxwellGroup.State} {J : ℝ → MaxwellGroup.State}

theorem move_slice (h : ∀ i, LimitBox C (g i)) (e : ℝ) (U : Spacetime → Values)
    {φ : Weight} (k : ∀ i, ContDiff ℝ 2 (φ i)) (x : ℝ × Space)
    (l : StoppedCell P s L (cellsOf L g (WithLp.toLp 2 x))) :
    slice (movePart e L g U φ) x = integralTest
      (Transport.streaming masses (charges e) φ x.1 x.2 (U (WithLp.toLp 2 x)))
      (cellsOf L g (WithLp.toLp 2 x)) := by
  let v := U (WithLp.toLp 2 x)
  have m (i) : Continuous (fun p : Space =>
      Transport.streaming masses (charges e) φ x.1 x.2 v (i,p)) := by
    have a : Continuous (fun p : Space => fderiv ℝ (φ i) (x.1,x.2,p)) :=
      ((k i).continuous_fderiv (by norm_num)).comp (by fun_prop)
    have b : Continuous (fun p : Space => ((1:ℝ),Average.V (masses i) p,(0:Space))) :=
      continuous_const.prodMk ((Average.V_smooth (masses_pos i)).continuous.prodMk continuous_const)
    exact a.clm_apply (b.add ((kick_cont (masses_pos i) (charges e i)).clm_apply continuous_const))
  rw [integralTest,integral_prod _ (l.integrable
    (φ:=Transport.streaming masses (charges e) φ x.1 x.2 v) m),integral_count]
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [cropped_slot h L (WithLp.toLp 2 x) i] with p hp
  rw [hp]
  rfl

def FieldOn (T L e : ℝ) (g : SpaceSlots) (Y : Space → MaxwellGroup.Fiber) (H : Space → Space)
    (b : Space) (r : ℝ) (U : Spacetime → Values) :=
  ∃ V J, FieldData masses (charges e) T L g Y b r V J ∧
    ∀ᵐ u ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (ball b r),
      U (WithLp.toLp 2 (u,x)) = Transport.pair (forced V (fun y => -J y) u) H x

theorem FieldOn.compatible (a : FieldOn T L e g Y H b r U)
    {z : Space} {ρ : ℝ} (v : FieldData masses (charges e) t L g Y z ρ V J)
    (lt : t ≤ T) :
    ∀ᵐ u ∂volume.restrict (Ioc 0 t), ∀ᵐ x, x ∈ ball b r → x ∈ ball z ρ →
      U (WithLp.toLp 2 (u,x)) = Transport.pair (forced V (fun y => -J y) u) H x := by
  obtain ⟨V₀,J₀,a,h⟩ := a
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right lt) le_rfl) h,
    ae_restrict_mem measurableSet_Ioo] with u hu k
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hu,
    a.overlap v ⟨k.1.le,k.2.le.trans lt⟩ (Ioo_subset_Icc_self k)] with x hx j p q
  rw [hx p,Transport.pair,Transport.pair,j p q]

end Lab

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
