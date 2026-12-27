/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelCapTransportBackground

/-! # Passage to the limit on a time interval before the momentum stop -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Transport

open scoped RealInnerProductSpace

variable {b : Space} {r T : ℝ}

variable {D : ℕ → Field} {c : ℕ → Space} {H : Space → Space}
    {U : ℝ → MaxwellGroup.State} {W : ℕ → ℝ → MaxwellGroup.State}

variable {S C L : ℝ} {τ : ℕ → ℝ} {a : ℕ → Space} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {f : ℕ → ℝ → Total} {s : Sensors} {P : Parameters}

def stateAt (L : ℝ) (g : Fin 6 → Spacetime → Space → ℝ) (t : ℝ) (x : Space) :=
  cellsOf L g (WithLp.toLp 2 (t,x))

def lab (τ : ℕ → ℝ) (L : ℝ) (F : Fin 6 → ℕ → Spacetime → Space → ℝ)
    (a : ℕ → Space) (z : ℕ → ℕ) (n : ℕ) (t : ℝ) (x : Space) :=
  familyOf L (aligned τ F a z) n (WithLp.toLp 2 (t,x))

theorem slices (w : Sample τ f S L C a s P F z g) (l : T < S) (b : Space) (r : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      (∀ᵐ x ∂volume.restrict (ball b r),
        CellLimit P s L (fun n => lab τ L F a z n t x) (stateAt L g t x)) ∧
      ∀ n, T < τ (z n) → ∀ᵐ x ∂volume.restrict (ball b r),
        lab τ L F a z n t x = atPoint (f (z n) t) (x + a (z n)) := by
  have k : MeasurableSet (slab S) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst _ _ _).measurable
  have e := ae_all_iff.mpr (aligned_cell w.represents w.cap a z)
  filter_upwards [patch_ae k w.regional.cells T,ae_restrict_of_ae e,
    ae_restrict_mem measurableSet_Ioc] with t p eq d
  have j : t ∈ Ioo 0 S := ⟨d.1,d.2.trans_lt l⟩
  refine ⟨ae_restrict_of_ae (p.mono fun _ q => q j),?_⟩
  intro n m
  exact ae_restrict_of_ae ((eq n).mono fun _ u => u ⟨d.1,d.2.trans_lt m⟩)

def tested (b : Space) (r L : ℝ) (g : Fin 6 → Spacetime → Space → ℝ)
    (ψ : ℝ → Probe) (U : ℝ → MaxwellGroup.State) (H : Space → Space) (t : ℝ) :=
  ∫ x in ball b r, integralTest (ψ t x (pair (U t) H x)) (stateAt L g t x)

/-- Uniform local energy convergence and convergence of the incident field
are sufficient for all time-integrated tests with linear field growth. -/
theorem test_limit (w : Sample τ f S L C a s P F z g) (p : T ∈ Ico 0 S)
    (h : Background D (a ∘ z) b r T H)
    (d : TendstoUniformlyOn (fun n t => localization b r (W n t))
      (fun t => localization b r (U t)) atTop (Icc 0 T))
    {A : ℝ} (l : ∀ t ∈ Icc 0 T, ‖U t‖ ≤ A)
    {ψ : ℝ → Probe} {M : ℝ} (j : ∀ t, LinearGrowth (ψ t) M)
    {Y : ℕ → ℝ → ℝ} (m : ∀ n, Continuous (Y n))
    (eval : ∀ n t, Y n t = ∫ x in ball b r,
      evalAt (ψ t) (f (z n) t) (a (z n)) (pair (W n t) (incident D (a ∘ z) n t)) x) :
    Tendsto (fun n => ∫ t in (0:ℝ)..T, Y n t) atTop
      (𝓝 (∫ t in (0:ℝ)..T, tested b r L g ψ U H t)) := by
  simp only [intervalIntegral.integral_of_le p.1]
  obtain ⟨B,q⟩ := h.pair_bound d l
  have e : ∀ᶠ n in atTop, T < τ (z n) := by
    obtain ⟨v,a,b⟩ := exists_between p.2
    exact (w.mono.tendsto_atTop.eventually (w.reach v b)).mono fun _ l => a.trans_le l
  have u := slices w p.2 b r
  have me n t := pair_meas (W n t) (incident_cont D (a ∘ z) n t).measurable
  have ie n t := pair_int (W n t) (incident_int D (a ∘ z) b r n t)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => capacity s L M * (volume.real (ball b r) + B))
    (.of_forall fun n => (m n).aestronglyMeasurable) ?_
    (integrableOn_const measure_Ioc_lt_top.ne) ?_
  · filter_upwards [q,e] with n v l
    filter_upwards [u,ae_restrict_mem measurableSet_Ioc] with t y g
    have s' : ∀ᵐ x ∂volume.restrict (ball b r), StoppedCell P s L
        (atPoint (f (z n) t) (x+a (z n))) := by
      filter_upwards [y.1,y.2 n l] with x i a
      rw [← a]
      exact i.seq n
    rw [eval]
    exact ((j t).dominated (me n t) (ie n t) s').2.trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (v t (Ioc_subset_Icc_self g)))
        (capacity_nonneg s L (j t).nonneg))
  filter_upwards [u,ae_restrict_mem measurableSet_Ioc] with t y g'
  simp_rw [eval]
  exact (j t).product (B := fun n => lab τ L F a z n t) (g := stateAt L g t)
    (f := fun n => f (z n) t) (c := a ∘ z)
    (pair_meas (U t) h.meas) (pair_int (U t) h.localInt)
    (fun n => me n t) (fun n => ie n t) (h.pair_limit d (Ioc_subset_Icc_self g')) y.1
    (e.mono fun n l => y.2 n l)

end Transport

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
