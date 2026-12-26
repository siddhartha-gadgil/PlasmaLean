/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackDoubleLayer

/-! # Continuous surface moments as three families of coordinate dipoles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Fields MeasureTheory Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Fields.QSRank Vacuum

private theorem coordinate_frames :
    ∃ u v : Fin 3 → Space, (∀ k, LinearIndependent ℝ ![u k,v k]) ∧
      ∀ k, cross (u k) (v k) = coordVec k := by
  let a : Fin 3 → Fin 3 := ![1,2,0]
  let b : Fin 3 → Fin 3 := ![2,0,1]
  refine ⟨fun k => coordVec (a k),fun k => coordVec (b k),?_,?_⟩
  · intro k
    have ne : a k ≠ b k := by fin_cases k <;> decide
    apply Fintype.linearIndependent_iff.mpr
    intro f z i
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at z
    fin_cases i
    · simpa [Forms.coordVec_apply,ne,ne.symm] using congrArg (fun x : Space => x (a k)) z
    · simpa [Forms.coordVec_apply,ne,ne.symm] using congrArg (fun x : Space => x (b k)) z
  · intro k
    ext j
    fin_cases k <;> fin_cases j <;> simp [a,b,cross,crossProduct,coordVec]

private theorem moment_square (g : AnglePoint → Space) :
    (∫ q, g q ∂cellMeasure) = ∫ q : ↥angularCell, g q ∂squareMeasure := by
  refine Eq.trans ?_ (integral_subtype (s := angularCell)
    (measurableSet_Icc.prod measurableSet_Icc) g).symm
  rw [cellMeasure,Measure.restrict_congr_set Ioc_ae_eq_Icc,Measure.prod_restrict,
    Measure.volume_eq_prod ℝ ℝ]
  rfl

theorem moment_frames (i : CurvedFace) {K : Set Space} (sub : K ⊆ core i.R i.z)
    {w : AnglePoint → Space} (cw : Continuous w) {μ : ℝ} (pm : 0 < μ) :
    ∃ (F : Fin 3 × ↥angularCell → Frame K) (c : Fin 3 × ↥angularCell → ℝ),
      Continuous (fun q => (F q).centre) ∧ Continuous (fun q => (F q).u) ∧
      Continuous (fun q => (F q).v) ∧ Continuous c ∧
      EqOn (fun y => ∫ q, fderiv ℝ inverseCube (y-i.toTestFace.map q) (w q) ∂cellMeasure)
        (fun y => ∫ q, c q • dipole μ (F q).centre (F q).u (F q).v y
          ∂Measure.count.prod squareMeasure) (core i.R i.z) := by
  obtain ⟨u,v,ind,cr⟩ := coordinate_frames
  let F : Fin 3 × ↥angularCell → Frame K := fun q =>
    ⟨i.toTestFace.map q.2,u q.1,v q.1,
      fun hq => disjoint_left.mp i.core_off (sub hq) (mem_range_self _), ind q.1⟩
  let c : Fin 3 × ↥angularCell → ℝ := fun q => (-μ/4)⁻¹ * w q.2 q.1
  have ce : Continuous (fun q => (F q).centre) :=
    (i.ak.continuous.comp continuous_subtype_val).comp continuous_snd
  have cc : Continuous c := by
    apply continuous_const.mul
    have ck : Continuous (fun k : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) k : Space →L[ℝ] ℝ)) :=
      continuous_of_discreteTopology
    exact (ck.comp continuous_fst).clm_apply ((cw.comp continuous_subtype_val).comp continuous_snd)
  refine ⟨F,c,ce,(continuous_of_discreteTopology (f := u)).comp continuous_fst,
    (continuous_of_discreteTopology (f := v)).comp continuous_fst,cc,?_⟩
  intro y hy
  have off (q) : y ≠ (F q).centre := fun e => disjoint_left.mp i.core_off hy ⟨q.2,e.symm⟩
  let G := fun q => c q • dipole μ (F q).centre (F q).u (F q).v y
  have form (q) : G q = c q • (-μ/4) •
      fderiv ℝ inverseCube (y-(F q).centre) (coordVec q.1) := by
    unfold G
    rw [dipole_value μ _ _ _ (off q)]
    simp only [F,cr]
  have cf : Continuous (fun q => fderiv ℝ inverseCube (y-(F q).centre)) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    have df := (inverseCube_contDiffOn.contDiffAt
      (isOpen_ne.mem_nhds (sub_ne_zero.mpr (off q)))).continuousAt_fderiv (by simp)
    exact df.comp (f := fun q => y-(F q).centre) (continuous_const.sub ce).continuousAt
  have cg : Continuous G := by
    rw [funext form]
    exact cc.smul ((continuous_const (y := -μ/4)).smul (cf.clm_apply
      ((continuous_of_discreteTopology (f := coordVec)).comp continuous_fst)))
  have : CompactSpace ↥angularCell :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have ig : Integrable G (Measure.count.prod squareMeasure) :=
    cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ q, fderiv ℝ inverseCube (y-i.toTestFace.map q) (w q) ∂cellMeasure) = ∫ q, G q ∂Measure.count.prod squareMeasure
  rw [moment_square,integral_prod_symm G ig]
  apply integral_congr_ae
  filter_upwards with q
  rw [integral_count]
  have coeff (k : Fin 3) :
      G (k,q) = fderiv ℝ inverseCube (y-i.toTestFace.map q) (w q k • coordVec k) := by
    rw [form,map_smul,smul_smul]
    have eq : c (k,q) * (-μ/4) = w q k := by
      change (-μ/4)⁻¹ * w q k * (-μ/4) = w q k
      field_simp
    rw [eq]
  simp only [coeff,← map_sum]
  congr 1
  ext j
  fin_cases j <;> simp [Fin.sum_univ_three,coordVec]

end PlasmaLean.Circular.CoilControl.SmoothBoundary
