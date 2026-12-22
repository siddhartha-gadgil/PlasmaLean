/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackEnergyFace
public import PlasmaLean.Design.CircularWallPlasmaFlux

/-! # The core divergence theorem by translation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow



namespace SmoothBoundary

open Construction.Flow.Persist Axis Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical

theorem translate_boundary (i : CurvedFace)
    (out : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (cp : IsCompact (closure (core i.R i.z))) {P : Space → ℝ} (c : ContDiff ℝ 1 P)
    (v : Space) :
    (∫ x in core i.R i.z, fderiv ℝ P x v) =
      ∫ q, i.area q * (P (i.toTestFace.map q) * inner ℝ v (-i.N q)) ∂cellMeasure := by
  let D := core i.R i.z
  have op : IsOpen D :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  let Φ := fun t : ℝ => Homeomorph.addRight (t • v)
  have m : SmoothPath Φ := by
    constructor
    · intro x; change x + (0:ℝ) • v = x; simp
    · change ContDiff ℝ 2 (fun p : ℝ × Space => p.2 + p.1 • v)
      fun_prop
    · change ContDiff ℝ 2 (fun p : ℝ × Space => p.2 - p.1 • v)
      fun_prop
  have dx (x : Space) : HasDerivAt (fun s => Φ s x) v 0 := by
    simpa [Φ] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have reg : ContDiff ℝ 1 (fun p : ℝ × Space => P (Φ p.1 p.2)-P p.2) :=
    (c.comp (m.forward.of_le (by norm_num))).sub (c.comp contDiff_snd)
  have rate := volume_test_rate op.measurableSet cp
    (G := fun p => P (Φ p.1 p.2)-P p.2) (g := fun x => fderiv ℝ P x v)
    (fun _ _ => reg.contDiffAt) (fun x _ => by simp [m.start])
    (fun x _ => ((show HasFDerivAt P (fderiv ℝ P x) (Φ 0 x) by
      rw [m.start]; exact (c.differentiable one_ne_zero x).hasFDerivAt).comp_hasDerivAt
      (f := fun s => Φ s x) 0 (dx x)).sub_const (P x))
  obtain ⟨f,lim,ch⟩ := i.face_sweep m out axis isOpen_univ (subset_univ _) c.continuous.continuousOn
  have eq : i.surfaceRate Φ P =
      ∫ q, i.area q * (P (i.toTestFace.map q) * inner ℝ v (-i.N q)) ∂cellMeasure := by
    simp only [CurvedFace.surfaceRate,CurvedFace.normalSpeed,(dx _).deriv,Complex.ofReal_re]
  rw [← eq]
  apply tendsto_nhds_unique rate
  apply lim.congr'
  filter_upwards [ch] with s hs
  have ip : IntegrableOn P D := (c.continuous.continuousOn.integrableOn_compact cp).mono_set
    subset_closure
  have is : IntegrableOn P (Φ s '' D) :=
    (c.continuous.continuousOn.integrableOn_compact (cp.image (Φ s).continuous)).mono_set
      (image_mono subset_closure)
  have js : IntegrableOn (fun x => P (Φ s x)) D :=
    ((c.continuous.comp (Φ s).continuous).continuousOn.integrableOn_compact cp).mono_set
      subset_closure
  have e := integral_gain_loss op.measurableSet
    ((Φ s).isOpenMap _ op).measurableSet hs.1.1 hs.1.2 ip is
  have sh : (∫ x in Φ s '' D, P x) = ∫ x in D, P (Φ s x) := by
    rw [← integral_indicator ((Φ s).isOpenMap _ op).measurableSet,
      ← integral_indicator op.measurableSet,← integral_add_right_eq_self _ (s • v)]
    apply integral_congr_ae
    filter_upwards with x
    change (Φ s '' D).indicator P (Φ s x) = _
    simp [Set.indicator,(Φ s).injective.mem_set_image]
  change i.change (f s) P / s = (∫ x in D, P (Φ s x) - P x) / s
  rw [CurvedFace.change,← e,sh,integral_sub js ip]

end SmoothBoundary

end PlasmaLean.Circular.CoilControl
