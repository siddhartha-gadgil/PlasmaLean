/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelCapTransportBackground
public import PlasmaLean.Design.CircularMovingGraphRelCapTraceBackground
public import PlasmaLean.Design.CircularMovingGraphRelBackgroundState

/-! # Incident fields for the fixed device and at a limiting sheet -/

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

variable {k : ℕ → MaxwellGroup.Kernel} {ε : ℕ → ℝ}

theorem Background.of_error (m : Measurable H) (i : IntegrableOn H (ball b r))
    (d : ∀ t ∈ Icc 0 T, Tendsto (fun n => ∫ x in ball b r, ‖H x - incident D c n t x‖)
      atTop (𝓝 0))
    (l : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T,
      (∫ x in ball b r, ‖H x - incident D c n t x‖) ≤ 1) :
    Background D c b r T H := by
  refine ⟨m,i,d,(∫ x in ball b r, ‖H x‖) + 1,?_⟩
  filter_upwards [l] with n q t p
  have e := incident_int D c b r n t
  calc
    _ ≤ ∫ x in ball b r, ‖H x‖ + ‖H x - incident D c n t x‖ := by
      apply integral_mono e.norm (i.norm.add (i.sub e).norm)
      intro x
      exact le_trans (norm_le_norm_sub_add _ (H x))
        (le_of_eq (by rw [norm_sub_rev,add_comm]; rfl))
    _ ≤ _ := by
      rw [show (∫ x in ball b r, ‖H x‖ + ‖H x - incident D c n t x‖) = _ from
        integral_add i.norm (i.sub e).norm]
      exact add_le_add le_rfl (q t p)

theorem Background.fixed (h : MemLp H 2 volume) (m : Measurable H)
    (unit : ∀ n, (k n).UnitAt (ε n)) (thin : Tendsto ε atTop (𝓝 0))
    (bg : ∀ n t x, (D n).val t x = ∫ y, (k n).f (x-y) • H y)
    (b : Space) (r T : ℝ) : Background D (fun _ => 0) b r T H := by
  let Z := RelBackground.coilState h
  have v := MaxwellGroup.Kernel.blend_tendsto unit thin (tendsto_const_nhds (x:=Z))
  have i : IntegrableOn H (ball b r) := by
    have : IsFiniteMeasure (volume.restrict (ball b r)) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact measure_ball_lt_top⟩
    exact (h.restrict _).integrable (by norm_num)
  let E := fun n => ‖readB‖ * (Real.sqrt (volume.real (ball b r)) * ‖Z - (k n).blend Z‖)
  have e : Tendsto E atTop (𝓝 0) := by
    have u := (((tendsto_const_nhds (x:=Z)).sub v).norm.const_mul
      (Real.sqrt (volume.real (ball b r)))).const_mul ‖readB‖
    simpa using u
  have q (n : ℕ) (t : ℝ) : ∫ x in ball b r, ‖H x - incident D (fun _ => 0) n t x‖ ≤ E n := by
    have g := field_int (Z - (k n).blend Z) b r
    calc
      _ ≤ ∫ x in ball b r, ‖readB‖ * ‖(Z - (k n).blend Z : MaxwellGroup.State) x‖ := by
        apply integral_mono_ae (i.sub (incident_int D _ b r n t)).norm (g.norm.const_mul _)
        filter_upwards [ae_restrict_of_ae (RelBackground.coil_ae h),
          ae_restrict_of_ae (Lp.coeFn_sub Z ((k n).blend Z)),
          ae_restrict_of_ae ((k n).blend_observe Z)] with x a w o
        simp only [incident,zero_add,bg,← RelBackground.incident_convolution h (k n) t x,
          RelBackground.incident_eq,w,Pi.sub_apply,o]
        have l := readB.le_opNorm (Z x - (k n).observe Z x)
        rwa [map_sub,show readB (Z x) = H x from
          (congrArg readB a).trans (RelBackground.read_magnetic _)] at l
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left ((field_bound _ b r).trans
          (mul_le_mul_of_nonneg_left (localization_bound _ _ _) (Real.sqrt_nonneg _)))
          (norm_nonneg _)
  refine of_error m i (fun t _ => squeeze_zero
    (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => q n t) e) ?_
  filter_upwards [e.eventually (gt_mem_nhds zero_lt_one)] with n l t _
  exact (q n t).trans l.le

end Transport

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
