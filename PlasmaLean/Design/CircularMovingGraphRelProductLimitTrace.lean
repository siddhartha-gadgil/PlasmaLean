/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitPassage
public import PlasmaLean.Design.CircularMovingGraphRelCapTransportTime

/-! # Identifying the time slices against every compact test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Sample

variable {S C L : ℝ} {T : ℕ → ℝ} {c : ℕ → Space} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {f : ℕ → ℝ → Total} {s : Sensors} {P : Parameters} {K : Set Spacetime}
    {ψ : Spacetime → Species.Momentum → ℝ}
    {φ : Weight} {A : ℝ}

/-- Phase pairing of the limiting representative from velocity averaging,
at a specified time. -/
def phaseMoment (L : ℝ) (g : Fin 6 → Spacetime → Space → ℝ) (φ : Weight) (t : ℝ) :=
  ∫ x, integralTest (cellTest φ (WithLp.toLp 2 (t,x))) (Transport.stateAt L g t x)

theorem phase_moment (h : Test φ) (a : Space) (t : ℝ) (u : Total) :
    moment (offsetTest a φ) t u =
      ∫ x, integralTest (cellTest φ (WithLp.toLp 2 (t,x))) (atPoint u (x+a)) := by
  rw [offset_moment h]
  apply integral_congr_ae
  filter_upwards [(measurePreserving_add_right volume a).quasiMeasurePreserving.ae
    (RelFiber.curry_ae ENNReal.one_ne_top u)] with x l
  apply integral_congr_ae
  filter_upwards [l] with y j
  exact congrArg (· * _) j.symm

def phaseProbe (φ : Weight) (t : ℝ) : Transport.Probe :=
  fun x _ => cellTest φ (WithLp.toLp 2 (t,x))

theorem phase_growth (h : Test φ) :
    ∃ C, ∀ t, Transport.LinearGrowth (phaseProbe φ t) C := by
  obtain ⟨C,d⟩ := h.bound
  refine ⟨|C|,fun t => ⟨abs_nonneg _,?_,?_,?_⟩⟩
  · have y : Continuous (fun z : Fin 6 × (ℝ × Point) => φ z.1 z.2) :=
      continuous_prod_of_discrete_left.mpr h.cont
    exact y.comp (show Continuous (fun z : Space × Transport.Values × Species.Momentum =>
      (z.2.2.1,t,z.1,z.2.2.2)) by fun_prop)
  · intro x u y
    have e := d t (x,y)
    rw [Complex.norm_real] at e
    exact (e.trans (le_abs_self C)).trans
      (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)))
  · intro x u v y
    simp only [phaseProbe,sub_self,norm_zero]
    positivity

theorem phase_support (h : Test φ) :
    ∃ r, ∀ t x, x ∉ ball (0:Space) r → ∀ v : Cell,
      integralTest (cellTest φ (WithLp.toLp 2 (t,x))) v = 0 := by
  have cp : IsCompact (⋃ i, tsupport (φ i)) := isCompact_iUnion fun i => (h.supp i).isCompact
  obtain ⟨r,b⟩ := (cp.image continuous_snd.fst).isBounded.subset_ball 0
  refine ⟨r,fun t x l v => ?_⟩
  apply integral_eq_zero_of_ae
  filter_upwards with y
  have m : (t,x,y.2) ∉ tsupport (φ y.1) :=
    fun q => l (b ⟨_,mem_iUnion.mpr ⟨_,q⟩,rfl⟩)
  change v y * φ y.1 (t,x,y.2) = _
  rw [image_eq_zero_of_notMem_tsupport m,mul_zero]
  rfl

/-- A single null set of times works for all compact tests. On its
complement the canonical endpoint moments agree with the same localized
phase distribution used to compute the collision and field terms. -/
theorem phase_trace (w : Sample T f S L C c s P F z g) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 S), ∀ φ, Test φ →
      Tendsto (fun n => moment (offsetTest (c (z n)) φ) t (f (z n) t)) atTop
        (𝓝 (phaseMoment L g φ t)) := by
  have mk : MeasurableSet (Mild.Pulse.slab S) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst _ _ _).measurable
  have e := ae_all_iff.mpr (aligned_cell w.represents w.cap c z)
  have p : ∀ᵐ t ∂volume, t ≠ S := by simp [ae_iff]
  filter_upwards [patch_ae mk w.regional.cells S,ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae p,ae_restrict_of_ae e] with t d l q y
  have a : t ∈ Ioo 0 S := ⟨l.1,lt_of_le_of_ne l.2 q⟩
  intro φ h
  obtain ⟨r,off⟩ := phase_support h
  obtain ⟨D,j⟩ := phase_growth h
  have b (v : Space → Cell) :
      (∫ x, integralTest (cellTest φ (WithLp.toLp 2 (t,x))) (v x)) =
        ∫ x in ball (0:Space) r, integralTest (cellTest φ (WithLp.toLp 2 (t,x))) (v x) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x o => off t x o _)).symm
  simp_rw [phase_moment h,phaseMoment]
  rw [b (Transport.stateAt L g t)]
  have eq (n) := b (fun x => atPoint (f (z n) t) (x+c (z n)))
  simp_rw [eq]
  exact (j t).product (B := fun n => Transport.lab T L F c z n t)
    (g := Transport.stateAt L g t) (f := fun n => f (z n) t) (c := c ∘ z)
    (U := fun _ => 0) (W := fun _ _ => 0)
    measurable_const (integrable_zero _ _ _) (fun _ => measurable_const)
    (fun _ => integrable_zero _ _ _) (by simp)
    (ae_restrict_of_ae (d.mono fun _ b => b a))
    ((eventually_inside w.reach w.mono a).mono fun n l =>
      ae_restrict_of_ae ((y n).mono fun _ g => g l))

end Sample

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
