/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumCost

/-! # Weak velocity moments for one common scattering rate -/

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

variable {β' : Fin 6 → ℝ} {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
  {r : Measurement dc} {r' : Measurement dd} {U : Set Space} {H : Species.Phase → ℝ}

variable {G G' : Space → Space → ℝ} {C R : ℝ}

theorem LocalProbe.compare (l : LocalProbe G U L A C)
    (u : IsCompact U) (bA : ‖A‖ ≤ R)
    (g : Good r K t) (g' : Good r' K t) (q : α i = β' i) :
    ‖score r i G t U - score r' i G t U‖ ≤ C * budgetPrice U (K+K) L R * t := by
  let H := remainder r t - remainder r' t
  have f : Angular.Bound H (K+K) := g.bound.sub g'.bound
  have p := g.live.1.le
  obtain ⟨m,j⟩ := budget_ok f u i L bA
  rw [score,score,← integral_sub (l.integrable g i u) (l.integrable g' i u)]
  refine (norm_integral_le_of_norm_le (m.const_mul (C*t)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem u.measurableSet,ae_restrict_of_ae (g.difference g' q),
      ae_restrict_of_ae (slot_mem f.mem i).integrable_sq.prod_right_ae] with z hz s j
    unfold Relaxation.sample
    rw [← integral_sub (sample_finite (G z) (l.supp z) (l.cont z) _ _)
      (sample_finite (G z) (l.supp z) (l.cont z) _ _)]
    refine slice_le (mul_nonneg l.pos p) j ?_ ?_
    · filter_upwards [species_ae (r.traces.support t z) i,
        species_ae (r'.traces.support t z) i] with v h h' hv
      rw [h (mt mem_closedBall_zero_iff.mp hv.not_ge),
        h' (mt mem_closedBall_zero_iff.mp hv.not_ge),sub_self]
    filter_upwards [s,species_ae (r.traces.support t z) i,
      species_ae (r'.traces.support t z) i] with v h y y'
    by_cases m : ‖v‖ ≤ L
    · rw [← sub_mul,h,norm_mul,norm_mul,Real.norm_of_nonneg p]
      refine (mul_le_mul_of_nonneg_left (l.cost z hz v m)
        (mul_nonneg p (norm_nonneg _))).trans_eq ?_
      unfold H
      ring
    rw [y (mt mem_closedBall_zero_iff.mp m),y' (mt mem_closedBall_zero_iff.mp m),
      sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg l.pos p) (by positivity)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left j (mul_nonneg l.pos p)).trans_eq (by ring)

def tensor (a h : Space → ℝ) (z p : Space) := a z*h p

theorem tensor_probe (ca : Continuous a) (ch : Continuous h) (kh : HasCompactSupport h)
    (C₀ C : ℝ) (p : 0 ≤ C₀) (q : 0 ≤ C)
    (b₀ : ∀ z, ‖a z‖ ≤ C₀) (b : ∀ z, ‖z‖ ≤ L → ‖h z‖ ≤ C) :
    LocalProbe (tensor a h) U L 0 (C₀*C) := by
  refine ⟨?_,?_,?_,mul_nonneg p q,?_⟩
  · exact (ca.measurable.comp measurable_fst).mul (ch.measurable.comp measurable_snd)
  · exact fun z => continuous_const.mul ch
  · intro z
    refine HasCompactSupport.intro kh.isCompact ?_
    intro w hw
    rw [tensor,image_eq_zero_of_notMem_tsupport hw,mul_zero]
  intro z _ v m
  rw [tensor,norm_mul]
  exact (mul_le_mul (b₀ _) (b v m) (norm_nonneg _) p).trans
    (le_mul_of_one_le_right (mul_nonneg p q) (le_add_of_nonneg_right (norm_nonneg _)))

theorem tensor_eq (ka : HasCompactSupport a) (r : Measurement d) (h : Space → ℝ)
    (t : ℝ) (i : Fin 6) :
    Relaxation.moment i a h r.cells t = score r i (tensor a h) t (tsupport a) := by
  have c : IsCompact (tsupport a) := ka
  unfold Relaxation.moment score
  rw [Relaxation.support_integral c.measurableSet (fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz,zero_mul])]
  apply integral_congr_ae
  filter_upwards with z
  rw [Relaxation.sample,Relaxation.sample,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  unfold tensor
  ring

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
