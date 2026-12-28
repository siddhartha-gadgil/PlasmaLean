/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentFluxBalance

/-! # Time-integrated thin-cut estimate on the regularized kinetic equation -/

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


/-- Time integral of the absolute azimuthal component over a patch.
Positions, momenta and currents here use the kinetic normalization. -/
def across (T e L : ℝ) (K : Set Space) (c : Space) (f : ℝ → Total) :=
  ∫ t in Ioc 0 T, absolute e L K c (f t)

def rateCost (R L C e ρ N T A K J : ℝ) :=
  (slopeCost R L C e ρ N T + T * actionCost R L C A K J e)/2

def glancingCost (R L C e T : ℝ) := T * area R * glance e L C / 2

include r in
theorem pulse_comparison (pr : 0 < R) (pb : 0 < b) (bh : b ≤ h) (h₁ : h ≤ 1)
    (ht : T ∈ Icc 0 T₀) (ten : T ≤ 10) (pc : 0 ≤ C) (bd : ∀ t ∈ Icc 0 T, M+t*N ≤ C)
    (wide : Q ≤ L) (off : ∀ t ∈ Icc 0 T, Supported L (f t))
    (pa : 0 < a) (pδ : 0 < δ) {A : ℝ} (g : GateBound e a L angle A)
    (pk : 0 ≤ K) (d : ∀ x, ‖fderiv ℝ (cap pr) x‖ ≤ K)
    (z : ℝ) (c : Space)
    (field : ∀ t ∈ Icc 0 T, energy (E k pt Y) (B k pt D Y) t c R ≤ J) :
    (2*b)⁻¹ * across T e L (patch R z b) c f ≤
      2*|e| * ((2*h)⁻¹ * amount T L (patch (R+1) z h) c f) +
      rateCost R L C e ρ N T A K J * √h + glancingCost R L C e T * a := by
  let φ := Sample.offsetTest c (probe pr z b h L e a)
  let U := slope meas δ e (E k pt Y) (B k pt D Y) φ f
  let Z := actionCost R L C A K J e * √h + area R * glance e L C * a
  let X (t) := absolute e L (patch R z b) c (f t)
  let W (t) := stock L (patch (R+1) z h) c (f t)
  have y := temporal_int r.evolution.equation.cont
    (fun _ l => off _ (Ioc_subset_Icc_self l)) e c
  have x : IntegrableOn X (Ioc 0 T) := (y (patch R z b)).1
  have w : IntegrableOn W (Ioc 0 T) := (y (patch (R+1) z h)).2
  obtain ⟨i,j⟩ := slope_bound r pr pb bh h₁ ht pc bd wide off z a c
  have l : IntegrableOn U (Ioc 0 T) := i.integrableOn_Ioc
  have z₁ := w.const_mul (2/h * |e|)
  have s : IntegrableOn (fun t => U t + 2/h * |e| * W t) (Ioc 0 T) := l.add z₁
  have inequality : (∫ t in Ioc 0 T, b⁻¹ * X t) ≤
      ∫ t in Ioc 0 T, U t + 2/h * |e| * W t + Z := by
    apply integral_mono_ae (x.const_mul _) (s.add (integrable_const Z))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t k₀
    have a₀ := Ioc_subset_Icc_self k₀
    exact slice_bound pr pb bh h₁ pa meas pδ g pk d (Icc_subset_Icc_right ten a₀) pc
      ((r.evolution.box t (Icc_subset_Icc_right ht.2 a₀)).mono (bd t a₀))
      (off t a₀) (field t a₀) z
  rw [integral_const_mul,integral_add s (integrable_const Z),integral_add l z₁,integral_const_mul,
    setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left ht.1,smul_eq_mul] at inequality
  have key := inequality.trans (add_le_add
    (add_le_add (show (∫ t in Ioc 0 T, U t) ≤ _ from j) le_rfl) le_rfl)
  change (2*b)⁻¹ * (∫ t in Ioc 0 T, X t) ≤
    2*|e| * ((2*h)⁻¹ * (∫ t in Ioc 0 T, W t)) + _ + _
  rw [show (2*b)⁻¹ * (∫ t in Ioc 0 T, X t) = (b⁻¹ * ∫ t in Ioc 0 T, X t)/2 by
    rw [mul_inv]; ring]
  refine (div_le_div_of_nonneg_right key (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold rateCost glancingCost Z
  rw [mul_inv]
  ring

end Conduction.Transit.Flux
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
