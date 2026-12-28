/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentFluxEndpoint

/-! # Pulses and the signed action balance -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval ContDiff
namespace Conduction.Transit.Flux
open Rel.Average Rel.Kernel.Local.Reaction Pulse RelJump

variable {h b R z t T L e a : ℝ} {p x u : Space}


variable {T₀ ρ M N Q R₀ δ C K J : ℝ} {G : ℝ → Cell → Cell}
    {src : Mild.Source (charges e) T₀ ρ M N Q G}
    {angle : Fin 6 → ℝ → ℝ} {meas : ∀ i, Measurable (angle i)}
    {k : MaxwellGroup.Kernel} {pt : 0 ≤ T₀} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {Y : MaxwellGroup.History T₀} {f : ℝ → Total}

variable (r : Mild.Pulse src meas masses masses_pos k pt D δ R₀ x₀ u₀ Y f)


def slope (meas : ∀ i, Measurable (angle i)) (δ e : ℝ) (D H : Flight.Field)
    (φ : Weight) (f : ℝ → Total) (t : ℝ) :=
  Pulse.moment φ t ((multi meas δ).generator 1 δ (f t)) +
    Pulse.moment (stream masses (charges e) D H φ) t (f t)

include r in
theorem signed_balance {φ : Weight} (reg : Test φ) (sm : ∀ i, ContDiff ℝ 1 (φ i))
    (ht : T ∈ Icc 0 T₀) :
    let U := slope meas δ e (E k pt Y) (B k pt D Y) φ f
    Continuous U ∧ (∫ t in Ioc 0 T, U t) = Pulse.moment φ T (f T) - Pulse.moment φ 0 (f 0) -
      ∫ t in Ioc 0 T, Pulse.moment φ t (src.spatial t (f t) - ρ • f t) := by
  intro U
  have l := r.evolution.equation.cont
  have g : Continuous (fun t => (multi meas δ).generator 1 δ (f t)) :=
    ((multi meas δ).generator 1 δ).continuous.comp l
  have v := reg.continuous_moment g
  have w := (stream_test masses (charges e) (E k pt Y) (B k pt D Y) sm reg.supp
    masses_pos).continuous_moment l
  have z := r.evolution.equation.initial
    (Species.streaming masses (charges e) masses_pos (E k pt Y) (B k pt D Y)) pt
  have b₀ := r.test_identity sm ht
  rw [Sample.split_net r reg T,← z,intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1] at b₀
  refine ⟨v.add w,?_⟩
  unfold U slope
  rw [integral_add v.integrableOn_Ioc w.integrableOn_Ioc]
  linarith only [b₀]

def sourceCap (ρ M N : ℝ) := ρ*M+N+ρ*M

theorem sourceCap_pos (u : 0 ≤ ρ) (v : 0 ≤ M) (w : 0 ≤ N) : 0 ≤ sourceCap ρ M N := by
  unfold sourceCap
  positivity

def slopeCost (R L C e ρ N T : ℝ) :=
  2 * endpointCost R L C e + T * endpointCost R L (sourceCap ρ C N) e

include r in
theorem slope_bound (pr : 0 < R) (pb : 0 < b) (bh : b ≤ h) (h₁ : h ≤ 1)
    (ht : T ∈ Icc 0 T₀) (pc : 0 ≤ C) (bd : ∀ t ∈ Icc 0 T, M+t*N ≤ C)
    (wide : Q ≤ L) (off : ∀ t ∈ Icc 0 T, Supported L (f t)) (z a : ℝ) (c : Space) :
    let φ := Sample.offsetTest c (probe pr z b h L e a)
    let U := slope meas δ e (E k pt Y) (B k pt D Y) φ f
    Continuous U ∧ (∫ t in Ioc 0 T, U t) ≤ slopeCost R L C e ρ N T * √h := by
  intro φ U
  have reg : Test φ := Sample.offset_test _ (probe_regular pr).1
  have sm : ∀ i, ContDiff ℝ 1 (φ i) := Sample.offset_smooth _ (probe_regular pr).2
  obtain ⟨j,s⟩ := signed_balance r reg sm ht
  have v (t : ℝ) (u : t ∈ Icc 0 T) := r.evolution.box t (Icc_subset_Icc_right ht.2 u)
  have endp (t : ℝ) (u : t ∈ Icc 0 T) : ‖Pulse.moment φ t (f t)‖ ≤ endpointCost R L C e * √h :=
    endpoint_bound pr pb bh h₁ pc (Column.test_box ((v t u).mono (bd t u))) (off t u) _ _ _ _ _
  let W (t) := Pulse.moment φ t (src.spatial t (f t) - ρ • f t)
  let B₀ := endpointCost R L (sourceCap ρ C N) e * √h
  have b₀ : ‖∫ t in Ioc 0 T, W t‖ ≤ T * B₀ := by
    refine (norm_integral_le_of_norm_le (integrable_const B₀) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t l
      have t₀ := Ioc_subset_Icc_self l
      obtain ⟨a₀,k⟩ := Column.spatial_cost src (Icc_subset_Icc_right ht.2 t₀)
        wide (bd t t₀) (v t t₀) (off t t₀)
      exact endpoint_bound pr pb bh h₁ (sourceCap_pos src.safe.loss pc src.safe.growth) a₀ k _ _ _ _ _
    rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left ht.1,smul_eq_mul]
  refine ⟨j,?_⟩
  have p := endp T (right_mem_Icc.mpr ht.1)
  have q := endp 0 (left_mem_Icc.mpr ht.1)
  simp only [Real.norm_eq_abs] at p q b₀
  unfold U
  rw [s,slopeCost]
  unfold W B₀ at b₀
  linarith only [p,q,b₀,le_abs_self (Pulse.moment φ T (f T)),neg_le_abs (Pulse.moment φ 0 (f 0)),
    neg_le_abs (∫ t in Ioc 0 T, W t)]

end Conduction.Transit.Flux
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
