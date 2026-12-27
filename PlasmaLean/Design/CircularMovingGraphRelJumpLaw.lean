/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWaveZoneTransport
public import PlasmaLean.Design.CircularMovingGraphGasAngularPolar
public import PlasmaLean.Design.CircularMovingGraphAngleTestWeak

/-! # Six angular jumps on phase density spaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelJump
open Fields MeasureTheory Set Filter Topology WaveZone Bath
open scoped ENNReal RealInnerProductSpace

abbrev Density {P : Type} [MeasurableSpace P] (μ : Measure P) (p : ℝ≥0∞) :=
  Lp ℝ p ((volume : Measure Space).prod μ)

structure Law {P : Type} [MeasurableSpace P] (μ : Measure P) where
  run : Turn → P → P
  preserves : ∀ k, MeasurePreserving (run k) μ μ

namespace Law
variable {P : Type} [MeasurableSpace P] {μ : Measure P} [SFinite μ]
    (Y : Law μ) (p : ℝ≥0∞) [Fact (1 ≤ p)]

def phase (k : Turn) (z : Space × P) := (z.1,Y.run k z.2)

theorem mp (k : Turn) : MeasurePreserving (Y.phase k) ((volume : Measure Space).prod μ) ((volume : Measure Space).prod μ) :=
  (MeasurePreserving.id volume).prod (Y.preserves k)

def pull (k : Turn) : Density μ p →ₗᵢ[ℝ] Density μ p :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (Y.mp k)

theorem pull_ae (k : Turn) (u : Density μ p) :
    ⇑(Y.pull p k u) =ᵐ[(volume : Measure Space).prod μ] u ∘ Y.phase k :=
  Lp.coeFn_compMeasurePreserving _ (Y.mp k)

theorem travels (k : Turn) : WaveZone.Travels (Y.pull 2 k) 0 :=
  ⟨Y.phase k,Y.pull_ae 2 k,ae_of_all _ (fun z => le_of_eq (dist_self z.1)),Y.mp k⟩

def mix : Density μ p →L[ℝ] Density μ p :=
  ∑ k, (1/6:ℝ) • (Y.pull p k).toContinuousLinearMap

theorem mix_apply (u : Density μ p) :
    Y.mix p u = ∑ k, (1/6:ℝ) • Y.pull p k u := by
  simp [mix]

theorem mix_contract (u : Density μ p) : ‖Y.mix p u‖ ≤ ‖u‖ := by
  rw [mix_apply]
  refine (norm_sum_le _ _).trans_eq ?_
  simp [norm_smul,Turn,Fintype.card_prod]

theorem local_contract (u : PhaseL2 μ) (a : Space) (r : ℝ) :
    ‖restrictBall a r (Y.mix 2 u)‖ ≤ ‖restrictBall a r u‖ := by
  rw [mix_apply]
  exact scatter_contract (w:=fun _ => 1/6) (fun _ => by norm_num)
    (by norm_num [Turn,Fintype.card_prod]) Y.travels u a r

theorem mix_ae (u : Density μ p) :
    ∀ᵐ z ∂(volume : Measure Space).prod μ, Y.mix p u z = (∑ k, u (Y.phase k z))/6 := by
  rw [mix_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun k => (1/6:ℝ) • Y.pull p k u),
    ae_all_iff.mpr (fun k => Y.pull_ae p k u),
    ae_all_iff.mpr (fun k => Lp.coeFn_smul (1/6:ℝ) (Y.pull p k u))] with z h a b
  rw [h,Finset.sum_apply]
  simp_rw [b,Pi.smul_apply,a,Function.comp_apply,smul_eq_mul,← Finset.mul_sum]
  ring

theorem mix_mono : Monotone (Y.mix p) := by
  intro u v h
  apply (Lp.coeFn_le _ _).mp
  have m (k) := (Y.mp k).quasiMeasurePreserving.ae ((Lp.coeFn_le u v).mpr h)
  filter_upwards [Y.mix_ae p u,Y.mix_ae p v,ae_all_iff.mpr m] with z a b d
  rw [a,b]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => d k) (by norm_num)

theorem mix_positive {u : Density μ p} (h : 0 ≤ u) : 0 ≤ Y.mix p u :=
  (map_zero (Y.mix p)).symm.trans_le (Y.mix_mono p h)

theorem mix_preserves {u : Density μ p} {S : Set (Space × P)}
    (h : ∀ᵐ z ∂(volume : Measure Space).prod μ, z ∉ S → u z = 0)
    (e : ∀ k z, Y.phase k z ∈ S → z ∈ S) :
    ∀ᵐ z ∂(volume : Measure Space).prod μ, z ∉ S → Y.mix p u z = 0 := by
  filter_upwards [Y.mix_ae p u,ae_all_iff.mpr (fun k =>
    (Y.mp k).quasiMeasurePreserving.ae h)] with z a b d
  rw [a,Finset.sum_eq_zero (fun k _ => b k (mt (e k z) d)),zero_div]

end Law

end PlasmaLean.Circular.Construction.Flow.Persist.RelJump
