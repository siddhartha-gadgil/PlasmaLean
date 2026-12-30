/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumReading

/-! # Reading the measured total current as six signed fluxes -/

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

variable {σ : ℝ}

theorem current_add {f h : Species.Phase → ℝ} (m : MemLp f 2 Species.ν)
    (n : MemLp h 2 Species.ν) (q L : ℝ) :
    toCurrent q L (f+h) = toCurrent q L f + toCurrent q L h := by
  simpa only [add_sub_cancel_left] using subtract q L (m.add n) m

theorem current_sum (m : MemLp H 2 Species.ν) (q L : ℝ) :
    toCurrent q L H = ∑ i, toCurrent q L (screen i H) := by
  have e : (∑ i, screen i H) = H := by
    ext ⟨z,i,v⟩
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp [screen]
    · intro j _ ne
      simp [screen,ne.symm]
    simp
  have h (s : Finset (Fin 6)) :
      MemLp (∑ i ∈ s, screen i H) 2 Species.ν ∧
      toCurrent q L (∑ i ∈ s, screen i H) = ∑ i ∈ s, toCurrent q L (screen i H) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,Finset.sum_empty]
      refine ⟨MemLp.zero,?_⟩
      apply Lp.ext
      filter_upwards [toCurrent_eq q L MemLp.zero,Lp.coeFn_zero Fiber 2 (volume : Measure Space)]
        with z h j
      simp only [h,j,currentPart,Pi.zero_apply,zero_smul,integral_zero]
    | @insert i s hs ih =>
      rw [Finset.sum_insert hs,Finset.sum_insert hs,current_add (screen_mem i m) ih.1,ih.2]
      exact ⟨(screen_mem i m).add ih.1,rfl⟩
  simpa only [e] using (h Finset.univ).2

theorem current_represented (r : Measurement dc) (H : Species.Phase → ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10),
      dc.evolution.J t = toCurrent (chargeUnit ε) L (realized r H t) := by
  filter_upwards [realized_rep r H,proper r H,r.traces.slices,
    dc.evolution.whole.current] with t h k j e
  apply Lp.ext
  filter_upwards [h.2,j,e,toCurrent_eq (chargeUnit ε) L h.1,uncut_part (chargeUnit ε) h.1 k]
    with z f w u b y
  unfold Transport.stateAt at w
  rw [u,sourceMoment,← w,b,y.2]
  apply integral_congr_ae
  filter_upwards [f] with p hp
  rw [hp]

theorem current_read (r : Measurement dc) (ha : MemLp a 2 volume) (E : Space) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10),
      reader a E (dc.evolution.J t) = ∑ i, charges (chargeUnit ε) i * flux r i a E t := by
  filter_upwards [current_represented r 0,realized_rep r 0,
    ae_all_iff.mpr (fun i => flux_read r 0 ha i E)] with t f w h
  rw [f,current_sum w.1,map_sum]
  exact Finset.sum_congr rfl fun i _ => h i

theorem integrated_current (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) (E : Space)
    (ht : t ∈ Icc (0:ℝ) 10) :
    (∫ s in Ioc 0 t, reader a E (dc.evolution.J s)) =
    ∑ i, charges (chargeUnit ε) i * totalFlux r i a E t := by
  have m : Ioc (0:ℝ) t ⊆ Icc 0 10 := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2)
    (current_read r (value_mem ca.continuous ka) E)),integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  intro i _
  exact (((flux_cont r p i E ca ka).integrableOn_compact isCompact_Icc).mono_set m).const_mul _

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
