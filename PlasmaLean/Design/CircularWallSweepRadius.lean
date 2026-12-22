/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSignedTube
public import PlasmaLean.Design.CircularWallTubeChart

/-! # Identification of pressure sweeps with signed physical layer integrals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

namespace CurvedFace
variable (i : CurvedFace)

theorem sweep_radius {Ω : Set Space} (op : IsOpen Ω) (sub : range i.toTestFace.map ⊆ Ω) :
    ∃ d : ℝ, 0 < d ∧ ∀ (m : i.Motion) (s : ℝ), Continuous (fun q => m.h q s) →
      (∀ q, |m.h q s| < d) → (∀ q r, m.a q r = i.factorAt (r,q)) →
      ∀ P : Space → ℝ, ContinuousOn P Ω →
      m.SweepIntegrable P s ∧ m.swept P s = i.change (fun q => m.h q s) P := by
  obtain ⟨r,pr,inc⟩ := i.emb.periodicTorus.isCompact_range_torusMap.exists_cthickening_subset_open
    op sub
  obtain ⟨δ,pδ,inj⟩ := i.tube_injective
  let d := min δ r
  have pd : 0 < d := lt_min pδ pr
  have jd : InjOn i.tube (Ioo (-d) d ×ˢ angularOpen) :=
    inj.mono (prod_mono (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _))
      (min_le_left _ _)) Subset.rfl)
  have maps : MapsTo i.tube (Icc (-d) d ×ˢ univ) Ω := by
    intro p hp
    apply inc
    apply mem_cthickening_of_dist_le _ (i.toTestFace.map p.2) _ _ (mem_range_self _)
    simp only [tube,ray,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_neg,i.unit,mul_one,
      Real.norm_eq_abs]
    exact (abs_le.mpr hp.1).trans (min_le_right _ _)
  refine ⟨d,pd,?_⟩
  intro m s ch sh a P cp
  have c := cp.comp (i.tube_analytic i.normal_analytic).continuous.continuousOn maps
  obtain ⟨eq,int⟩ := i.signed_tube pd jd ch sh c
  unfold Motion.SweepIntegrable Motion.swept Motion.sweepIntegrand
  simp_rw [a]
  refine ⟨⟨int,Eventually.of_forall ?_⟩,eq.symm⟩
  intro z
  have b : MapsTo (fun t => (t,z)) (uIcc (0:ℝ) (m.h z s)) (Icc (-d) d ×ˢ univ) := by
    intro t ht
    obtain ⟨l,u⟩ := abs_lt.mp (sh z)
    exact ⟨⟨(le_min (neg_nonpos.mpr pd.le) l.le).trans ht.1,
      ht.2.trans (max_le pd.le u.le)⟩,trivial⟩
  exact ((c.mul i.factor_cont.continuousOn).comp
    (continuous_id.prodMk continuous_const).continuousOn b).intervalIntegrable

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
