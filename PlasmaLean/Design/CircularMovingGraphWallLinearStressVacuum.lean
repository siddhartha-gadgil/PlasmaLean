/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressBulk

/-! # A smooth representative of the gap response is curl free -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Stress
open Audit


variable {D : Set Space} {B Z V : Space → Space} {μ τ ρ : ℝ}
variable {Q w : ShellL2 D} {d : L2box D ℝ}

theorem cross_div_zero (cp : IsCompact (closure D)) (a : ContDiff ℝ 1 V)
    (b : ContDiff ℝ 1 Z) (s : tsupport V ⊆ interior D) :
    (∫ x in D, ⟪fieldCurl V x,Z x⟫) = ∫ x in D, ⟪fieldCurl Z x,V x⟫ := by
  have c := (crossBilinear.contDiff.comp a).clm_apply b
  have d : tsupport (fun x => cross (V x) (Z x)) ⊆ D := by
    refine (closure_mono (t := Function.support V) ?_).trans (s.trans interior_subset)
    intro x hx bad
    apply hx
    simp [show V x = 0 from bad,cross,crossProduct]
  apply sub_eq_zero.mp
  rw [← integral_sub (inner_int (mem cp (Audit.curl_cont a)) (mem cp b.continuous))
    (inner_int (mem cp (Audit.curl_cont b)) (mem cp a.continuous))]
  refine Eq.trans (integral_congr_ae ?_) (compact_div cp c d)
  filter_upwards with x
  exact (curl_div_pair a b x).symm

theorem unseen (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (c : ContDiff ℝ 1 V) (s : tsupport V ⊆ interior D) :
    WallVacuum.Invisible D ((mem cp (Audit.curl_cont c)).toLp (fieldCurl V)) := by
  rintro A ⟨Ω,o,su,k,h⟩
  obtain ⟨Z,z,_,e⟩ := cut_regular cp o su (by norm_num) k
  refine Eq.trans (integral_congr_ae ?_) ((cross_div_zero cp c z s).trans ?_)
  · filter_upwards [ae_restrict_mem md,(mem cp (Audit.curl_cont c)).coeFn_toLp] with x hx v
    rw [v,(e _ (subset_closure hx)).self_of_nhds]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  rw [fieldCurl,(e _ (subset_closure hx)).fderiv_eq,h _ (su (subset_closure hx)),inner_zero_left]

/-- The minimum-norm condition determines the curl in the whole open gap. -/
theorem curl_free (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (ae : ∀ᵐ x ∂volume.restrict D, x ∈ interior D)
    (b : ∀ z, WallVacuum.Invisible D z → ⟪Q,z⟫ = 0)
    (c : ContDiff ℝ 1 Z) (t : (Q : Space → Space) =ᵐ[volume.restrict D] Z) :
    ∀ᵐ x ∂volume.restrict D, fieldCurl Z x = 0 := by
  have m := mem cp (Audit.curl_cont c)
  have z : m.toLp _ = 0 := by
    apply test_zero cp ae
    intro A k h
    have p := b _ (unseen cp md k h)
    rw [← Audit.tested] at p
    refine Eq.trans (integral_congr_ae ?_) ((cross_div_zero cp k c h).symm.trans
      (Eq.trans (integral_congr_ae ?_) p))
    · filter_upwards [m.coeFn_toLp] with y hy
      rw [hy]
    filter_upwards [t] with y hy
    rw [hy,real_inner_comm]
  have e := m.coeFn_toLp
  rw [z] at e
  exact e.symm.trans (Lp.coeFn_zero _ _ _)

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
