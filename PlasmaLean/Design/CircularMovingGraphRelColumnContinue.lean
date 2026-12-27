/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnContinueBound
public import PlasmaLean.Design.CircularMovingGraphRelColumnCeiling

/-! # Continuation of the stopped planar sequence beyond every first exit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

theorem Stop.strict_of_bound {q : Fin 6 → ℝ} {R P T L S A : ℝ} {D : Field}
    (w : Stop q D R P T L S) (pa : 0 ≤ A)
    (b : ∀ t ∈ Icc 0 S, ∀ x ∈ closedBall (0:Space) R, ‖D.val t x‖ ≤ A)
    (large : P + ‖q‖*A*T < L) :
    S = T ∧ budget q D R P S < L := by
  have l : budget q D R P S < L := by
    refine lt_of_le_of_lt (add_le_add_right ?_ P) large
    have d := intervalIntegral.integral_mono_on (μ:=volume) w.pos.le
      (((peak_cont D R).const_mul ‖q‖).intervalIntegrable _ _)
      (intervalIntegrable_const (c:=‖q‖*A))
      (fun t ht => mul_le_mul_of_nonneg_left (peak_bound D pa (b t ht)) (norm_nonneg _))
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm S] at d
    exact d.trans (mul_le_mul_of_nonneg_left w.le (by positivity))
  exact w.endpt.resolve_left l.ne

variable {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i} {T M N P R W D L τ : ℝ}
    {ρ h S : ℕ → ℝ} {G : ℕ → ℝ → Total → Total} {p : 0 ≤ T} {k : ℕ → MaxwellGroup.Kernel}
    {x₀ : ℕ → Total} {u : ℕ → History T} {f : ℕ → ℝ → Total}
    {H : ℝ → Space} {v : MemLp (traceField axis W H) 2 volume}
    (r : ∀ n, Model m q pm (k n) p noField axis W (ρ n) M N P R (G n)
      (x₀ n) (RelBackground.coilState v) (u n) (f n))
    (unit : ∀ n, (k n).UnitAt (h n)) (small : ∀ n, h n ≤ 1)
    (tangent : ∀ z, H z 2 = 0) (bd : ∀ y, ‖H y‖ ≤ D)
    (wide : (R+T+T+1)+T+2+2*(R+T+T+1) ≤ W)
    (w : ∀ n, Stop q (E (k n) p (u n)) (R+T) P T L (S n))
    (lim : Tendsto S atTop (𝓝 τ)) {F : Screen}
    (conv : TendstoLocallyUniformly (fun n => stopField (r n).signal (S n)) F atTop)

include unit small tangent bd wide w lim conv

theorem eventual_strict {K : ℝ}
    (b : ∀ t ∈ Icc 0 τ, ∀ x, ‖F (t,x)‖ ≤ K)
    (large : P+‖q‖*(D+K+1)*T < L) :
    ∀ᶠ n in atTop, S n = T ∧ budget q (E (k n) p (u n)) (R+T) P (S n) < L := by
  have pt : 0 ≤ τ := ge_of_tendsto lim (Eventually.of_forall fun n => (w n).pos.le)
  have pk := (norm_nonneg _).trans (b 0 ⟨le_rfl,pt⟩ 0)
  have pd := (norm_nonneg _).trans (bd 0)
  filter_upwards [stopped_bound (fun n => (w n).pos.le) (fun n => (w n).le) lim conv b (R+T)]
    with n hn
  apply (w n).strict_of_bound (by positivity) _ large
  intro t ht x hx
  rw [((r n).planar (unit n) (small n) tangent wide (Icc_subset_Icc_right (w n).le ht) hx).1]
  have i : Planar.Line.Incident (profile (k n) (RelBackground.coilState v)) D :=
    ⟨(profile_cont _ _).measurable, profile_bound v (unit n) bd⟩
  have l : |⟪x,axis⟫| ≤ R+T := by
    have j := abs_real_inner_le_norm x axis
    rw [axis_norm,mul_one] at j
    exact j.trans (mem_closedBall_zero_iff.mp hx)
  rw [(Planar.Line.split _ _ _).1,add_assoc]
  exact (norm_add_le _ _).trans (add_le_add (Planar.Kinetic.incident_bound i _).1 (hn t ht _ l).1)

open Kernel.Local.Reaction Rel.Transfer

/-- Identification is used only on strictly shorter positive prefixes.
The limiting endpoint therefore needs no kinetic trace hypothesis. -/
theorem kinetic_continue {A C e : ℝ} {d : Calibrated} {par : Parameters}
    {rate : Fin 6 → Space → ℝ} {g : Fin 6 → ℝ × ℝ → Space → ℝ}
    {y₀ : ℝ → Cell} {Y : ℝ → Space} (pt : 0 < τ)
    (law : ∀ t ∈ Ioo 0 τ, Planar.Kinetic.Tested t e L d par rate
      (Planar.Line.electric Y (Planar.Kinetic.current e L g))
      (Planar.Line.magnetic Y (Planar.Kinetic.current e L g)) y₀ g)
    (bounds : ∀ t ∈ Ioo 0 τ, Planar.Kinetic.Bounds t C L par y₀ g)
    (incident : Planar.Line.Incident Y D)
    (energy : ∀ᵐ x, integralTest Planar.Kinetic.weight (y₀ x) ≤ A)
    (pa : 0 ≤ A)
    (neutral : ∀ᵐ x, integralTest (Planar.Kinetic.chargeTest e) (y₀ x) = 0)
    (id : ∀ t ∈ Ioo 0 τ, ∀ᵐ x, F (t,x) =
      (Planar.Line.electric 0 (Planar.Kinetic.current e L g) (t,x),
       Planar.Line.magnetic 0 (Planar.Kinetic.current e L g) (t,x)))
    (large : P+‖q‖*(D+Planar.Kinetic.ceiling e (A+D^2/2) (3899*par.rate) T+1)*T < L) :
    τ = T ∧ ∀ᶠ n in atTop, S n = T ∧ budget q (E (k n) p (u n)) (R+T) P (S n) < L := by
  have le := le_of_tendsto lim (Eventually.of_forall fun n => (w n).le)
  have a := kinetic_limit_bound pt le law bounds incident energy pa neutral id
  have b := eventual_strict r unit small tangent bd wide w lim conv a large
  exact ⟨tendsto_nhds_unique lim (tendsto_const_nhds.congr' (b.mono fun _ hn => hn.1.symm)),b⟩

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
