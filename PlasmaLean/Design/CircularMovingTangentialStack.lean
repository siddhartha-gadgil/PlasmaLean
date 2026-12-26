/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTangentialCurrent

/-! # Three-domain curl identities for weak shape fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open CurvedFace

open CoilControl.SmoothBoundary

open scoped ContDiff


open Frequency CoilControl PhaseData


open scoped RealInnerProductSpace

namespace GraphMetric
open AmbientShift

open ShapeDerivative

variable {U : Set Space} {A : Space → Space} {i o : CurvedFace} {m n s : ℕ} {v : gradientSpace U}
    {h k : Label}

private theorem curl_transfer (ca : ContDiff ℝ ∞ A) (ka : HasCompactSupport A)
    (L : gradientSpace U →L[ℝ] ℝ)
    (e : ∀ u : potentials, (∫ x in U, ⟪fieldCurl A x,gradient u.val x⟫) = L (testMap U u))
    (v : gradientSpace U) :
    (∫ x in U, ⟪fieldCurl A x,v.val x⟫) = L v := by
  have c : Continuous (fieldCurl A) := by
    have da := ca.continuous_fderiv (by simp)
    unfold fieldCurl curlOp
    fun_prop
  have kc : HasCompactSupport (fieldCurl A) := by
    refine (ka.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    simp [fieldCurl,hx,curlOp]
  rw [← volumeLoad_pair c kc]
  apply (testMap_dense U).induction_on (p := fun w => ⟪volumeLoad U c kc,w⟫ = L w) v
  · exact isClosed_eq (continuous_const.inner continuous_id) L.continuous
  exact fun u => (volumeLoad_test c kc u).trans (e u)

private theorem curl_div_test (ca : ContDiff ℝ ∞ A) (u : potentials) :
    ContDiff ℝ 1 (fun y => cross (A y) (gradient u.val y)) ∧
    (fun x => ⟪fieldCurl A x,gradient u.val x⟫) =
      fieldDiv (fun y => cross (A y) (gradient u.val y)) := by
  have c : ContDiff ℝ 1 A := ca.of_le (by simp)
  obtain ⟨cg,z⟩ := gradient_test (test_regularity u).1
  refine ⟨(crossBilinear.contDiff.comp c).clm_apply cg,?_⟩
  funext x
  rw [curl_div_pair c cg,show fieldCurl (gradient u.val) x = 0 from z x,
    inner_zero_left,sub_zero]

/-- Stokes' identity for the core gradient represented by its classical
tangential current. -/
theorem BoundaryCurrent.Represents.interior_flux {v : gradientSpace (PhaseData.core i.R i.z)}
    {J : BoundaryCurrent m i} (r : J.Represents v)
    (oi : i.Outward (PhaseData.core i.R i.z)) (axis : circle 0 ∈ PhaseData.core i.R i.z)
    (ci : IsCompact (closure (PhaseData.core i.R i.z)))
    (ca : ContDiff ℝ ∞ A) (ka : HasCompactSupport A) :
    (∫ x in PhaseData.core i.R i.z, ⟪fieldCurl A x,v.val x⟫) = -J.pair A := by
  obtain ⟨L,ev,et⟩ := r A ca
  rw [← ev]
  refine curl_transfer ca ka (-L) ?_ v
  intro u
  obtain ⟨c,d⟩ := curl_div_test ca u
  rw [d,core_gauss i oi axis ci c,neg_apply,et]

set_option maxHeartbeats 600000 in
theorem BoundaryCurrent.Represents.shell {v : gradientSpace (core o.R o.z \ core i.R i.z)}
    {J : BoundaryCurrent m i} {K : BoundaryCurrent m o} (r : J.Represents v)
    (t : K.Represents v) (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (ca : ContDiff ℝ ∞ A) (ka : HasCompactSupport A) :
    (∫ x in core o.R o.z \ core i.R i.z, ⟪fieldCurl A x,v.val x⟫) = J.pair A - K.pair A := by
  obtain ⟨L,ev,et⟩ := r A ca
  obtain ⟨M,fv,ft⟩ := t A ca
  rw [← ev,← fv]
  refine curl_transfer ca ka (L-M) ?_ v
  intro u
  obtain ⟨c,d⟩ := curl_div_test ca u
  rw [d,shell_gauss i o oi oo ci co axis nest c,sub_apply,et,ft]

theorem BoundaryCurrent.Represents.exterior {v : gradientSpace (core i.R i.z)ᶜ}
    {J : BoundaryCurrent m i} (r : J.Represents v)
    (oi : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z)))
    (ca : ContDiff ℝ ∞ A) (ka : HasCompactSupport A) :
    (∫ x in (core i.R i.z)ᶜ, ⟪fieldCurl A x,v.val x⟫) = J.pair A := by
  obtain ⟨L,ev,et⟩ := r A ca
  rw [← ev]
  refine curl_transfer ca ka L ?_ v
  intro u
  rw [i.curl_pair oi axis ci (ca.of_le (by simp)) ka (test_regularity u).1,et]

/-- Four oriented surface currents represent the three volume gradients
against all compactly supported smooth vector tests. -/
theorem angular_currents
    (a : gradientSpace (core i.R i.z)) (b : gradientSpace (core o.R o.z \ core i.R i.z))
    (c : gradientSpace (core o.R o.z)ᶜ)
    (ra : Angular n a) (rb : Angular n b) (rc : Angular n c)
    (hm : m+4 ≤ s) (hn : s+1 ≤ n)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z) :
    ∃ (J₁ J₂ : BoundaryCurrent m i) (J₃ J₄ : BoundaryCurrent m o),
      ∀ A : Space → Space, ContDiff ℝ ∞ A → HasCompactSupport A →
        (∫ x in core i.R i.z, ⟪fieldCurl A x,a.val x⟫) = -J₁.pair A ∧
        (∫ x in core o.R o.z \ core i.R i.z, ⟪fieldCurl A x,b.val x⟫) =
          J₂.pair A - J₃.pair A ∧
        (∫ x in (core o.R o.z)ᶜ, ⟪fieldCurl A x,c.val x⟫) = J₄.pair A := by
  have sep : Disjoint (range i.toTestFace.map) (range o.toTestFace.map) := by
    apply disjoint_left.mpr
    intro p hp
    have m : p ∈ closure (core i.R i.z) := by
      rw [i.closure_core_eq oi]
      exact .inr hp
    exact pathComponentIn_subset (nest m)
  obtain ⟨P,p,r⟩ := i.shift_pair o sep (1,0) (1,0)
  obtain ⟨Q,q,t⟩ := i.shift_pair o sep (0,1) (0,1)
  have ax := nest (subset_closure axis)
  obtain ⟨a,b⟩ := weak_cross_shell i o oi oo axis ci co nest
  obtain ⟨J₁,r₁⟩ := angular_current ra hm hn (weak_cross_core i o oi axis ci) sep.symm
    (core_measurable i) p.core_image q.core_image p q
  obtain ⟨J₂,r₂⟩ := angular_current rb hm hn a sep.symm (shell_measurable i o)
    (p.shell_image r) (q.shell_image t) p q
  obtain ⟨J₃,r₃⟩ := angular_current rb hm hn b sep (shell_measurable i o)
    (p.shell_image r) (q.shell_image t) r t
  obtain ⟨J₄,r₄⟩ := angular_current rc hm hn (weak_cross_exterior o i oo ax co) sep
    (core_measurable o).compl r.exterior_image t.exterior_image r t
  exact ⟨J₁,J₂,J₃,J₄,fun _ ca ka =>
    ⟨r₁.interior_flux oi axis ci ca ka,r₂.shell r₃ oi oo axis ci co nest ca ka,
      r₄.exterior oo ax co ca ka⟩⟩

/-- Four oriented surface currents represent the three volume gradients
against all compactly supported smooth vector tests. -/
theorem WeakShape.boundary_currents (w : WeakShape n i o h k) (hm : m+4 ≤ s) (hn : s+1 ≤ n)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z) :
    ∃ (J₁ J₂ : BoundaryCurrent m i) (J₃ J₄ : BoundaryCurrent m o),
      ∀ A : Space → Space, ContDiff ℝ ∞ A → HasCompactSupport A →
        (∫ x in core i.R i.z, ⟪fieldCurl A x,w.innerSide.val x⟫) = -J₁.pair A ∧
        (∫ x in core o.R o.z \ core i.R i.z, ⟪fieldCurl A x,w.shell.val x⟫) =
          J₂.pair A - J₃.pair A ∧
        (∫ x in (core o.R o.z)ᶜ, ⟪fieldCurl A x,w.outside.val x⟫) = J₄.pair A := by
  exact angular_currents w.innerSide w.shell w.outside w.innerData.angular w.shellData.angular w.outerData.angular
    hm hn oi oo axis ci co nest

end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
