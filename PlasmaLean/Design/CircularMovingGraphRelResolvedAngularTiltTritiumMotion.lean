/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumProbe

/-! # Uniform streaming costs on compact detectors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Tritium
open Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

theorem controlled_window {U : Set Space} (h : IsCompact U)
    (Z : MaxwellGroup.State) {f : Space → ℝ} {K : ℝ} (k : 0 ≤ K)
    (off : ∀ z, z ∉ U → f z = 0)
    (a : ∀ z ∈ U, ‖f z‖ ≤ K * (1 + ‖Z z‖)) :
    ‖∫ z, f z‖ ≤ K * (2 * volume.real U + ‖Z‖^2) := by
  have i : IntegrableOn (fun _ => (2:ℝ)) U := integrableOn_const h.measure_lt_top.ne
  have l : Integrable (fun z => ‖Z z‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp Z).aestronglyMeasurable).mp (Lp.memLp Z)
  rw [Relaxation.support_integral h.measurableSet off]
  refine (norm_integral_le_of_norm_le ((i.add l.integrableOn).const_mul K) ?_).trans ?_
  · filter_upwards [ae_restrict_mem h.measurableSet] with z hz
    refine (a z hz).trans (mul_le_mul_of_nonneg_left ?_ k)
    change 1 + ‖Z z‖ ≤ 2 + ‖Z z‖^2
    nlinarith [sq_nonneg (‖Z z‖-1)]
  simp only [integral_const_mul,Pi.add_apply]
  rw [integral_add i l.integrableOn,setIntegral_const,smul_eq_mul,mul_comm (volume.real U)]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) k
  refine (integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ fun z => sq_nonneg _) l).trans_eq ?_
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun z => (real_inner_self_eq_norm_sq _).symm)

theorem motion_bound (d₀ : BalancedPulse b W S w Λ L F hi rate) (r₀ : Measurement d₀)
    (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (ch : ContDiff ℝ 2 h) (kh : HasCompactSupport h) (i : Fin 6) :
    ∃ B ≥ (0:ℝ), ∀ {rate} {d : BalancedPulse b W S w Λ L F hi rate},
    ∀ r : Measurement d, ∀ t ∈ Icc (0:ℝ) 10,
      ‖∫ z, motion (chargeUnit ε) (pairField d t) r.cells (trial i a h) t z‖ ≤ B := by
  have u : IsCompact (tsupport a) := ka
  have m : Continuous (v.H ∘ Dilation.back Λ) :=
    v.field_continuous.comp (by unfold Dilation.back; fun_prop)
  obtain ⟨G,g⟩ := u.exists_bound_of_continuousOn m.continuousOn
  obtain ⟨A,p,q⟩ := probes ca ka
  obtain ⟨D,y,l,l'⟩ := twice_probes ch kh
  obtain ⟨Y,b',_⟩ := radius kh
  obtain ⟨_,w₁⟩ := (r₀.traces.box 0 0).exists
  have n := w₁.1.trans w₁.2
  have pg := Relaxation.price_nonneg (chargeUnit ε) i (abs_nonneg G)
  let K := flowPrice (chargeUnit ε) |G| (b.P.A+10*b.N) A D Y i
  have k : 0 ≤ K := by unfold K flowPrice; positivity
  let J := ‖field v d₀.width d₀.length‖ + |linearBound b w Λ L| * 10
  refine ⟨K*(2*volume.real (tsupport a)+J^2),by positivity,?_⟩
  intro rate d r t ht
  let Z := forced (field v d.width d.length) (fun s => -d.evolution.J s) t
  have c : ‖Z‖ ≤ J := by
    have q : ‖Z‖ ≤ ‖field v d.width d.length‖ + ‖Z - field v d.width d.length‖ := by
      simpa only [add_sub_cancel] using norm_add_le (field v d.width d.length)
        (Z - field v d.width d.length)
    refine q.trans ?_
    exact add_le_add le_rfl ((field_linear r ht).trans
      (mul_le_mul (le_abs_self _) ht.2 ht.1 (abs_nonneg _)))
  refine (controlled_window u Z k ?_ ?_).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) c 2)) k)
  · intro z hz
    rw [motion_two ca ch ht,Relaxation.sample]
    apply integral_eq_zero_of_ae
    filter_upwards with p
    rw [term_outside _ _ _ _ _ hz,mul_zero]
    rfl
  intro z hz
  rw [motion_two ca ch ht]
  have gv : ‖(pairField d t z).2‖ ≤ |G| := (g z hz).trans (le_abs_self _)
  have j (p' : Space) := term_two q l l' p y (chargeUnit ε) i z p' gv
  have e (p : Space) (hp : Y < ‖p‖) : term (chargeUnit ε) i a h z (pairField d t z) p = 0 :=
    term_large _ _ _ _ _ (fun f => hp.not_ge (mem_closedBall_zero_iff.mp (b' f)))
  refine (sample_bound (r.traces.box t z) i j e).trans ?_
  change volume.real (closedBall (0:Space) Y) * ((b.P.A+10*b.N) *
    (A*D*(Relaxation.price (chargeUnit ε) |G| i+1)*(1+‖Z z‖))) ≤ _
  unfold K flowPrice
  exact le_of_eq (by ring)

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
