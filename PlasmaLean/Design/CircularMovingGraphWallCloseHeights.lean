/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallClose

/-! # Closability of the fixed-wall perturbation operator -/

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
namespace WallClose

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D P Q W : Set Space} {l μ p q : ℝ} {X Y Z : ℕ → Space → Space}
    {f g : ℕ → Label}

theorem middle_ae (i : CurvedFace) (oi : i.Outward (core i.R i.z)) (reg : RegularMove Ψ)
    (ei : Ψ '' core i.R i.z = P) (op : IsOpen P) (oq : IsOpen Q) :
    ∀ᵐ y ∂volume.restrict (Q \ P), y ∈ interior (Q \ P) := by
  have c : ContDiff ℝ 1 (movedPoint Ψ i) :=
    (reg.smooth.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 15)).comp i.ak.contDiff
  have a : ∀ᵐ y ∂volume, y ∉ range (movedPoint Ψ i) := by
    apply ae_iff.mpr; simpa only [not_not,ofPred_mem_eq] using graph_range_null c.differentiable_one
  have cl : closure P = P ∪ range (movedPoint Ψ i) := by
    rw [← ei,← Ψ.image_closure,i.closure_core_eq oi,image_union,← range_comp]
    rfl
  filter_upwards [ae_restrict_mem (oq.measurableSet.diff op.measurableSet),
      ae_restrict_of_ae a] with y m h
  rw [Set.sdiff_eq,interior_inter,oq.interior_eq,interior_compl,cl]
  exact ⟨m.1,fun ab => ab.elim m.2 h⟩

def heightWork (K : Map3) (f : Label) (φ : Space → ℝ) :=
  ∫ z, faceJac K z * (φ (K z) * f z) ∂cellMeasure

private theorem moved_height (reg : RegularMove Ψ) (i : CurvedFace)
    {a : Space → Space} {h : Label}
    (e : ∀ q, ⟪a (movedPoint Ψ i q),movedNormal Ψ i q⟫ = h q) (φ : Space → ℝ) :
    movedFlux Ψ i (fun z => φ z • a z) = heightWork (movedPoint Ψ i) h φ := by
  apply integral_congr_ae
  filter_upwards with z
  rw [reg.flux_eq,real_inner_smul_left,e,reg.face_area]

theorem heights (r : ReferenceStack i o l μ p q U V D)
    (axis : circle 0 ∈ core i.R i.z) (reg : RegularMove Ψ)
    (ei : Ψ '' core i.R i.z = P) (eo : Ψ '' core o.R o.z = Q)
    (d : ∀ n, WallMotion i o Ψ W (f n) (g n) (X n) (Y n) (Z n))
    (x : Strong P X 0) (y : Strong (Q \ P) Y 0)
    (dx : Strong P (fun n => fieldDiv (X n)) 0)
    (dy : Strong (Q \ P) (fun n => fieldDiv (Y n)) 0)
    {φ : Space → ℝ} (c : ContDiff ℝ 1 φ) :
    Tendsto (fun n => heightWork (movedPoint Ψ i) (f n) φ) atTop (𝓝 0) ∧
    Tendsto (fun n => heightWork (movedPoint Ψ o) (g n) φ) atTop (𝓝 0) := by
  have cp : IsCompact (closure P) := by
    rw [← ei,← Ψ.image_closure]
    exact r.dom.ci.image Ψ.continuous
  have cq : IsCompact (closure (Q \ P)) := by
    have a : IsCompact (closure Q) := by
      rw [← eo,← Ψ.image_closure]
      exact r.dom.co.image Ψ.continuous
    exact a.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  have a := height_test cp (fun n => (d n).cx) x dx c
  have b := height_test cq (fun n => (d n).cy) y dy c
  have first : Tendsto (fun n => heightWork (movedPoint Ψ i) (f n) φ) atTop (𝓝 0) := by
    have w := a.neg
    rw [neg_zero] at w
    apply w.congr'
    filter_upwards with n
    have e := reg.gauss i r.oi axis r.dom.ci (c.smul (d n).cx)
    erw [ei,moved_height reg i (d n).first φ] at e
    exact neg_eq_iff_eq_neg.mpr e
  refine ⟨first,?_⟩
  have w := first.sub b
  rw [sub_zero] at w
  apply w.congr'
  filter_upwards with n
  have e : (∫ x in Q \ P, fieldDiv (fun z => φ z • Y n z) x) =
      movedFlux Ψ i (fun z => φ z • Y n z) - movedFlux Ψ o (fun z => φ z • Y n z) := by
    erw [← eo,← ei,← image_sdiff Ψ.injective,
      reg.div_change (r.dom.oo.measurableSet.diff r.dom.oi.measurableSet) (c.smul (d n).cy)]
    exact shell_gauss i o r.oi r.oo r.dom.ci r.dom.co axis r.nest
      (flux_divergence (reg.smooth.of_le (by norm_num)) reg.invert (c.smul (d n).cy)).1
  rw [moved_height reg i (d n).inner,moved_height reg o (d n).outer] at e
  rw [e,sub_sub_cancel]


theorem least_orthogonal {w : (Space → Space) → ℝ} {t : ShellL2 D}
    (cp : IsCompact (closure D)) (ht : WallVacuum.Least D w t)
    {z : ShellL2 D} (hz : WallVacuum.Invisible D z) : ⟪t,z⟫ = 0 := by
  obtain ⟨u,orth,_⟩ := ht.1.minimum cp
  exact (congrArg (fun a : ShellL2 D => ⟪a,z⟫) ((ht.1.unique cp).unique ht u)).trans
    (orth z hz)

theorem vacuum_close {T : ℕ → ShellL2 D} {t : ShellL2 D} {w : ℕ → (Space → Space) → ℝ}
    (cp : IsCompact (closure D)) (ls : ∀ n, WallVacuum.Least D (w n) (T n))
    (l : Tendsto T atTop (𝓝 t))
    (dec : ∀ a, ClosedTest (closure D) a → Tendsto (fun n => w n a) atTop (𝓝 0)) : t = 0 := by
  have hz : WallVacuum.Invisible D t := by
    intro a ca
    have m := (ca.mem cp).mono_measure (Measure.restrict_mono subset_closure le_rfl)
    rw [← shell_inner t m]
    apply tendsto_nhds_unique (l.inner tendsto_const_nhds)
    apply (dec a ca).congr'
    filter_upwards with n
    rw [shell_inner,(ls n).1.2 _ ca]
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  exact tendsto_nhds_unique (l.inner tendsto_const_nhds)
    ((tendsto_const_nhds (x := (0 : ℝ))).congr'
      (Eventually.of_forall fun n => (least_orthogonal cp (ls n) hz).symm))

theorem vacuum_decay {K₀ : Map3} {B : Space → Space} {Ω : Set Space}
    (k : IsCompact (range K₀)) (inc : range K₀ ⊆ closure D)
    (op : IsOpen Ω) (sub : range K₀ ⊆ Ω) (cb : ContDiffOn ℝ 1 B Ω)
    (dec : ∀ φ, ContDiff ℝ 1 φ →
      Tendsto (fun n => heightWork K₀ (g n) φ) atTop (𝓝 0))
    (a : Space → Space) (ca : ClosedTest (closure D) a) :
    Tendsto (fun n => -facePair K₀ B (g n) a) atTop (𝓝 0) := by
  obtain ⟨U,ou,su,cu,_⟩ := ca
  obtain ⟨φ,h,_,e⟩ := cut_regular k (op.inter ou)
    (subset_inter sub (inc.trans su)) (by norm_num)
    ((cb.mono inter_subset_left).inner ℝ (cu.mono inter_subset_right))
  have w := (dec φ h).neg
  rw [neg_zero] at w
  apply w.congr'
  filter_upwards with n
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards with y
  rw [(e _ (mem_range_self y)).self_of_nhds,real_inner_smul_left]
  ring

end WallClose
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
